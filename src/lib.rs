//! SqlToy Navigator for OpenIDEA.
//!
//! Java code references SqlToy SQL statements by string id —
//! `sqlToyLazyDao.findBySql("app_order_list", …)` — while the SQL itself
//! lives in `*.sql.xml` files as `<sql id="app_order_list">`. This plugin
//! indexes both sides so Go to Definition, Ctrl/⌘-Click, gutter markers,
//! Find Usages and Rename resolve across the Java/XML boundary, completes
//! sqlIds inside the DAO-call string, and reports ids that match no XML
//! definition as errors.

use openidea_plugin::indexing::{Anchor, DocumentIndexer, Document as IndexDoc, Edges};
use openidea_plugin::providers::{CompletionItem, CompletionKind, Document, LineMarker, Providers};
use openidea_plugin::text::{offset, position};
use openidea_plugin::{
    Diagnostic, Error, Invocation, Location, LogLevel, NotificationLevel, Plugin, Position, Project, Range, Severity,
    TextQuery, host, register_plugin,
};
use std::collections::BTreeMap;
use std::time::{Duration, Instant};

/// Every anchor key this plugin publishes starts with this prefix.
const KEY_PREFIX: &str = "sqltoy#";
/// How long a search-derived lookup is trusted.
const CACHE_TTL: Duration = Duration::from_secs(30);
/// Upper bounds for host text searches (kept well under indexer/provider limits).
const MAX_XML_HITS: u32 = 64;
const MAX_COMPLETIONS: u32 = 500;

fn range_of(text: &str, start: usize, end: usize) -> Range {
    Range::new(position(text, start), position(text, end))
}

fn ident_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c == b'$'
}

// ---------------------------------------------------------------------------
// XML side: `<sql id="…">` definitions in SqlToy sql files.
// ---------------------------------------------------------------------------

/// One `<sql id="…">` definition: the id and where the id value is written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqlDef {
    pub name: String,
    pub range: Range,
}

/// Parsed SqlToy XML.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SqlToyXml {
    pub defs: Vec<SqlDef>,
}

/// A file is treated as SqlToy SQL definitions when its name follows the
/// framework convention (`*.sql.xml`) or its text has the `<sqltoy>` root tag.
pub fn is_sqltoy_xml(path: &str, text: &str) -> bool {
    path.rsplit(['/', '\\']).next().is_some_and(|f| f.ends_with(".sql.xml")) || text.contains("<sqltoy")
}

/// Extracts `attr="value"` ranges (byte offsets of the value, quotes excluded)
/// inside the tag starting at `tag_start` (just past `<`).
fn tag_attr(text: &str, tag_start: usize, tag_end: usize, attr: &str) -> Option<(usize, usize)> {
    let tag = &text[tag_start..tag_end];
    let needle = format!("{attr}=\"");
    let i = tag.find(&needle)? + attr.len() + 2;
    let j = tag[i..].find('"')? + i;
    Some((tag_start + i, tag_start + j))
}

pub fn parse_xml(text: &str) -> SqlToyXml {
    let mut out = SqlToyXml::default();
    let bytes = text.as_bytes();
    let mut at = 0;
    while let Some(i) = text[at..].find('<') {
        let start = at + i + 1;
        at = start;
        if start >= bytes.len() {
            break;
        }
        let name: String = text[start..]
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '-')
            .collect();
        // Only `<sql …>` defines a statement (`<sqltoy>`, `<sql-extract>` and
        // friends are different tags; the identifier scan stops at `-`).
        if name != "sql" {
            continue;
        }
        // The tag's attribute area ends at the closing `>` of the open tag.
        let tag_end = text[start..]
            .find('>')
            .map_or(text.len(), |k| start + k);
        let Some((s, e)) = tag_attr(text, start, tag_end, "id") else {
            continue;
        };
        let id = &text[s..e];
        if !id.is_empty() {
            out.defs.push(SqlDef { name: id.to_owned(), range: range_of(text, s, e) });
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Java side: first string argument of a `…BySql(…)` DAO call.
// ---------------------------------------------------------------------------

/// One sqlId reference in Java: the id and where the id text is (quotes
/// excluded — anchors must cover exactly the name).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqlIdRef {
    pub name: String,
    pub range: Range,
}

/// The index just past the string/char literal opening at `bytes[from]`.
fn skip_literal(bytes: &[u8], from: usize) -> usize {
    let quote = bytes[from];
    let mut i = from + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            c if c == quote => return i + 1,
            _ => i += 1,
        }
    }
    i
}

/// The index just past a `//…` or `/*…*/` comment opening at `bytes[from]`.
fn skip_comment(bytes: &[u8], from: usize) -> usize {
    if bytes.get(from + 1) == Some(&b'/') {
        let mut i = from;
        while i < bytes.len() && bytes[i] != b'\n' {
            i += 1;
        }
        i
    } else {
        let mut i = from + 2;
        while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
            i += 1;
        }
        i + 2
    }
}

/// Finds every `…BySql("id"` call argument: a method whose name ends in
/// `BySql` (matching the SqlToy DAO API family: `findBySql`, `getBySql`,
/// `findTopBySql`, `updateBySql`, …) followed by a string literal first
/// argument. Strings and comments are skipped, so matches inside them never
/// count.
pub fn parse_java(text: &str) -> Vec<SqlIdRef> {
    let bytes = text.as_bytes();
    let needle = b"Sql";
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                i = skip_literal(bytes, i);
                continue;
            }
            b'/' => {
                if matches!(bytes.get(i + 1), Some(b'/') | Some(b'*')) {
                    i = skip_comment(bytes, i);
                    continue;
                }
                i += 1;
                continue;
            }
            _ => {}
        }
        if bytes[i..].starts_with(needle)
            && (i == 0 || ident_byte(bytes[i - 1]))
            && bytes.get(i + needle.len()).is_some_and(|&c| c == b'(')
        {
            let j = i + needle.len();
            // j now points at '('
            let mut k = j + 1;
            // Scan arguments for the first string literal.
            let mut found: Option<(usize, usize)> = None;
            let mut depth = 1;
            while k < bytes.len() && depth > 0 {
                // Skip whitespace
                while k < bytes.len() && (bytes[k] as char).is_whitespace() {
                    k += 1;
                }
                if k >= bytes.len() {
                    break;
                }
                let c = bytes[k];
                if c == b')' {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                    k += 1;
                } else if c == b'(' {
                    depth += 1;
                    k += 1;
                } else if c == b',' {
                    k += 1;
                } else if c == b'"' || c == b'\'' {
                    let quote = c;
                    let start = k + 1;
                    let mut e = start;
                    while e < bytes.len() && bytes[e] != quote && bytes[e] != b'\n' {
                        e += 1;
                    }
                    if e < bytes.len() && bytes[e] == quote {
                        found = Some((start, e));
                    }
                    break;
                } else {
                    // Skip a non-string argument: advance until the comma at
                    // this argument's own nesting level (parens, braces and
                    // brackets all nest — e.g. `new String[]{ "a", "b" }`) or
                    // the call's closing paren.
                    let mut arg_depth = 0;
                    while k < bytes.len() {
                        let ch = bytes[k];
                        if ch == b'(' || ch == b'{' || ch == b'[' {
                            arg_depth += 1;
                        } else if ch == b')' || ch == b'}' || ch == b']' {
                            if arg_depth == 0 {
                                break;
                            }
                            arg_depth -= 1;
                        } else if ch == b',' && arg_depth == 0 {
                            break;
                        } else if ch == b'"' || ch == b'\'' {
                            // Skip string literal inside argument.
                            let q = ch;
                            k += 1;
                            while k < bytes.len() && bytes[k] != q && bytes[k] != b'\n' {
                                k += 1;
                            }
                            if k < bytes.len() {
                                k += 1;
                            }
                            continue;
                        }
                        k += 1;
                    }
                }
            }
            if let Some((start, e)) = found {
                let id = &text[start..e];
                let plausible =
                    !id.is_empty() && id.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'));
                if plausible {
                    out.push(SqlIdRef { name: id.to_owned(), range: range_of(text, start, e) });
                }
                i = e + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn contains(r: Range, p: Position) -> bool {
    r.start <= p && p <= r.end
}

/// Escapes regex metacharacters in a literal id.
fn regex_escape(s: &str) -> String {
    s.chars()
        .flat_map(|c| matches!(c, '.' | '$' | '(' | ')' | '[' | ']' | '{' | '}' | '*' | '+' | '?' | '|' | '^' | '\\' | '"')
            .then_some('\\')
            .into_iter()
            .chain([c]))
        .collect()
}

/// The build module a path belongs to: the part before `src/` in a Maven or
/// Gradle layout (`z-module/src/main/…`); `None` for a flat layout.
fn module_key(path: &str) -> Option<&str> {
    path.find("/src/").or_else(|| path.find("\\src\\")).map(|i| &path[..i])
}

fn project_of(path: &str) -> Option<Project> {
    host::projects()
        .ok()?
        .into_iter()
        .filter(|p| p.root().is_ok_and(|r| path.starts_with(&r)))
        .max_by_key(|p| p.root().map(|r| r.len()).unwrap_or(0))
}

fn sql_def_query(id: &str) -> TextQuery {
    TextQuery {
        pattern: format!(r#"<sql\s+id\s*=\s*["']{}["']"#, regex_escape(id)),
        regex: true,
        case_sensitive: true,
        include: vec!["**/*.sql.xml".into()],
        ..Default::default()
    }
}

// ---------------------------------------------------------------------------
// The plugin.
// ---------------------------------------------------------------------------

/// Directory names to skip during indexing: build output, VCS internals,
/// dependency caches, and dist folders never contain source that matters
/// for SqlToy sqlId resolution.
const SKIP_DIRS: &[&str] = &["target", "build", "node_modules", ".git", "dist", "out"];

fn should_skip_path(path: &str) -> bool {
    path.split(['/', '\\']).any(|seg| SKIP_DIRS.contains(&seg))
}

#[derive(Default)]
pub struct Navigator {
    /// project root → sqlId → (when looked up, its XML definition, if any).
    def_index: BTreeMap<String, BTreeMap<String, (Instant, Option<Location>)>>,
    /// project root → sqlId → (when looked up, whether a definition exists).
    exists_index: BTreeMap<String, BTreeMap<String, (Instant, bool)>>,
    /// file path → sqlId references discovered during indexing (avoids search_text in line_markers).
    java_refs: BTreeMap<String, Vec<(String, Location)>>,
    /// `*.sql.xml` path → `<sql id>` definitions seen by the document
    /// indexer. Exact and host-call-free; kept current by re-indexing.
    xml_defs: BTreeMap<String, Vec<SqlDef>>,
    /// Indexing counters for periodic summary (avoid per-file INFO logging).
    java_files: usize,
    xml_files: usize,
    total_refs: usize,
    total_defs: usize,
}

impl Navigator {
    /// A definition the document indexer has seen: exact, no TTL, no host
    /// call. Prefers the module of `from` (multi-module apps repeat local
    /// sqlIds), then the project root, then anywhere.
    fn indexed_def(&self, id: &str, from: Option<&str>, root: Option<&str>) -> Option<Location> {
        let module = from.and_then(module_key);
        let mut same_project = None;
        let mut anywhere = None;
        for (path, defs) in &self.xml_defs {
            let Some(d) = defs.iter().find(|d| d.name == id) else { continue };
            let loc = Location { path: path.clone(), range: d.range };
            if module.is_some() && module_key(path) == module {
                return Some(loc);
            }
            if root.is_some_and(|r| path.starts_with(r)) {
                same_project.get_or_insert(loc.clone());
            }
            anywhere.get_or_insert(loc);
        }
        same_project.or(anywhere)
    }

    /// The XML definition of `id`: the document index first (exact, no host
    /// call), else a host text search (cached per project). The search is the
    /// slow path and only runs for ids the indexer has not reported yet.
    fn xml_def_for(&mut self, project: &Project, id: &str, from: Option<&str>) -> Option<Location> {
        let root = project.root().ok();
        if let Some(loc) = self.indexed_def(id, from, root.as_deref()) {
            return Some(loc);
        }
        let root = root?;
        let cache = self.def_index.entry(root.clone()).or_default();
        if let Some((at, hit)) = cache.get(id)
            && at.elapsed() < CACHE_TTL
        {
            return hit.clone();
        }
        let found = project.search_text(&sql_def_query(id), MAX_XML_HITS).ok();
        let hit = found.and_then(|f| {
            host::log(
                LogLevel::Debug,
                &format!("sqltoy-navigator: def search for {id:?} → {} matches", f.matches.len()),
            );
            f.matches.into_iter().find_map(|m| {
                let text = project.read_file(&m.location.path).ok()?;
                let xml = parse_xml(&text);
                xml.defs
                    .iter()
                    .find(|d| d.name == id)
                    .map(|d| Location { path: m.location.path.clone(), range: d.range })
            })
        });
        host::log(
            LogLevel::Debug,
            &format!("sqltoy-navigator: def for {id:?} → {:?}", hit.as_ref().map(|l| &l.path)),
        );
        cache.insert(id.to_owned(), (Instant::now(), hit.clone()));
        hit
    }

    /// The subset of `ids` defined by a `<sql id>` in any `*.sql.xml` file,
    /// using ONE batched regex search for the whole document. `None` when the
    /// host search fails: callers must not report missing ids then.
    fn search_defined(&mut self, project: &Project, ids: &[SqlIdRef]) -> Option<std::collections::BTreeSet<String>> {
        let alternatives: Vec<String> = ids.iter().map(|r| regex_escape(&r.name)).collect();
        let query = TextQuery {
            pattern: format!(r#"<sql\s+id\s*=\s*["'](?:{})["']"#, alternatives.join("|")),
            regex: true,
            case_sensitive: true,
            include: vec!["**/*.sql.xml".into()],
            ..Default::default()
        };
        let limit = (ids.len() as u32).saturating_mul(MAX_XML_HITS).max(1);
        let found = project.search_text(&query, limit).ok()?;
        host::log(
            LogLevel::Debug,
            &format!(
                "sqltoy-navigator: batched def search for {} ids → {} matches",
                ids.len(),
                found.matches.len()
            ),
        );
        let wanted: std::collections::BTreeSet<&str> = ids.iter().map(|r| r.name.as_str()).collect();
        Some(
            found
                .matches
                .iter()
                .filter_map(|m| extract_xml_id(&m.line))
                .filter(|id| wanted.contains(id.as_str()))
                .collect(),
        )
    }

    /// The reference under the caret, if any.
    fn ref_at(doc: &Document, at: Position) -> Option<SqlIdRef> {
        doc.language
            .eq_ignore_ascii_case("java")
            .then(|| parse_java(&doc.text).into_iter().find(|r| contains(r.range, at)))
            .flatten()
    }

    /// The typed text before the caret inside a `…BySql("…"` call and where a
    /// completion must stop replacing: the end of the whole sqlId when the
    /// literal is already closed (the caret may sit mid-id), the caret itself
    /// while the literal is still open.
    fn typed_in_call(doc: &Document, at: Position) -> Option<(String, Position)> {
        let cursor = offset(&doc.text, at)?;
        // Closed literal: the caret sits inside an already-quoted sqlId.
        if let Some(r) = parse_java(&doc.text)
            .into_iter()
            .find(|r| contains(r.range, at))
        {
            let start = offset(&doc.text, r.range.start)?;
            return Some((doc.text[start..cursor].to_owned(), r.range.end));
        }
        // Open literal: the call is still being typed, no closing quote yet.
        let refs = parse_java_open(&doc.text, cursor);
        let r = refs.into_iter().find(|r| offset(&doc.text, r.range.start).is_some_and(|s| s <= cursor))?;
        let start = offset(&doc.text, r.range.start)?;
        if cursor < start {
            return None;
        }
        Some((doc.text[start..cursor].to_owned(), at))
    }

    /// The first cached Java use site of `id`, preferring call sites in the
    /// same module and project as `doc_path`: multi-module apps repeat local
    /// sqlIds, and an arrow must not jump to another module's caller.
    fn cached_ref(&self, doc_path: &str, root: Option<&str>, id: &str) -> Option<Location> {
        let module = module_key(doc_path);
        let mut same_project = None;
        let mut anywhere = None;
        for (file, refs) in &self.java_refs {
            let Some(loc) = refs.iter().find(|(name, _)| name == id).map(|(_, loc)| loc) else { continue };
            // A module key is the path up to `src/`, so an equal key already
            // means the same project — no host lookup needed for this rank.
            if module.is_some() && module_key(file) == module {
                return Some(loc.clone());
            }
            if root.is_some_and(|r| file.starts_with(r)) {
                same_project.get_or_insert_with(|| loc.clone());
            }
            anywhere.get_or_insert_with(|| loc.clone());
        }
        same_project.or(anywhere)
    }

}

/// Like [`parse_java`], but also reports the still-unclosed string literal of
/// a call being typed (`findBySql("app_`): the id spans to end-of-line and is
/// not checked for the closing quote.
fn parse_java_open(text: &str, _cursor: usize) -> Vec<SqlIdRef> {
    let bytes = text.as_bytes();
    let needle = b"Sql";
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                i = skip_literal(bytes, i);
                continue;
            }
            b'/' => {
                if matches!(bytes.get(i + 1), Some(b'/') | Some(b'*')) {
                    i = skip_comment(bytes, i);
                    continue;
                }
                i += 1;
                continue;
            }
            _ => {}
        }
        if bytes[i..].starts_with(needle)
            && (i == 0 || ident_byte(bytes[i - 1]))
            && bytes.get(i + needle.len()).is_some_and(|&c| c == b'(')
        {
            let j = i + needle.len();
            let mut k = j + 1;
            let mut found: Option<(usize, usize, bool)> = None;
            let mut depth = 1;
            while k < bytes.len() && depth > 0 {
                while k < bytes.len() && (bytes[k] as char).is_whitespace() {
                    k += 1;
                }
                if k >= bytes.len() {
                    break;
                }
                let c = bytes[k];
                if c == b')' {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                    k += 1;
                } else if c == b'(' {
                    depth += 1;
                    k += 1;
                } else if c == b',' {
                    k += 1;
                } else if c == b'"' || c == b'\'' {
                    let quote = c;
                    let start = k + 1;
                    let mut e = start;
                    while e < bytes.len() && bytes[e] != quote && bytes[e] != b'\n' {
                        e += 1;
                    }
                    let closed = e < bytes.len() && bytes[e] == quote;
                    found = Some((start, e, closed));
                    break;
                } else {
                    // Skip a non-string argument: advance until the comma at
                    // this argument's own nesting level (parens, braces and
                    // brackets all nest — e.g. `new String[]{ "a", "b" }`) or
                    // the call's closing paren.
                    let mut arg_depth = 0;
                    while k < bytes.len() {
                        let ch = bytes[k];
                        if ch == b'(' || ch == b'{' || ch == b'[' {
                            arg_depth += 1;
                        } else if ch == b')' || ch == b'}' || ch == b']' {
                            if arg_depth == 0 {
                                break;
                            }
                            arg_depth -= 1;
                        } else if ch == b',' && arg_depth == 0 {
                            break;
                        } else if ch == b'"' || ch == b'\'' {
                            let q = ch;
                            k += 1;
                            while k < bytes.len() && bytes[k] != q && bytes[k] != b'\n' {
                                k += 1;
                            }
                            if k < bytes.len() {
                                k += 1;
                            }
                            continue;
                        }
                        k += 1;
                    }
                }
            }
            if let Some((start, e, closed)) = found {
                let id = &text[start..e];
                let plausible =
                    !id.is_empty() && id.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'));
                if plausible && !closed {
                    out.push(SqlIdRef { name: id.to_owned(), range: range_of(text, start, e) });
                }
                i = e.max(start) + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// Returns a glob that limits Java searches to the Maven/Gradle module
/// containing `path`. Falls back to all Java files when the module root
/// cannot be inferred.
fn module_java_glob(path: &str) -> String {
    let parts: Vec<&str> = path.split(['/', '\\']).collect();
    for i in 0..parts.len() {
        if i + 3 <= parts.len()
            && parts[i] == "src"
            && parts[i + 1] == "main"
            && (parts[i + 2] == "java" || parts[i + 2] == "resources")
        {
            let module_root = parts[..i].join("/");
            return format!("{}/src/main/java/**/*.java", module_root);
        }
    }
    "**/*.java".into()
}

fn extract_by_sql_id(line: &str) -> Option<String> {
    let i = line.find("BySql(")? + "BySql(".len();
    let rest = &line[i..];
    let start = rest.find(['"', '\''])? + 1;
    let rest = &rest[start..];
    let end = rest.find(['"', '\''])?;
    let id = &rest[..end];
    (!id.is_empty()).then(|| id.to_owned())
}

impl DocumentIndexer for Navigator {
    /// Publishes the cross-file graph: `<sql id>` definitions from SqlToy XML
    /// files, `…BySql("…")` references (and gutter markers on their lines)
    /// from Java files. The host answers Go to Definition, Ctrl/⌘-Click,
    /// Find Usages and Rename from this graph without calling the plugin.
    fn index(&mut self, doc: &IndexDoc) -> Edges {
        // Skip build output, VCS internals, dependency caches.
        if should_skip_path(&doc.path) {
            return Edges::default();
        }
        let mut edges = Edges::default();
        if doc.path.ends_with(".java") {
            let refs: Vec<(String, Location)> = parse_java(&doc.text)
                .into_iter()
                .map(|r| {
                    let loc = Location { path: doc.path.clone(), range: r.range };
                    (r.name, loc)
                })
                .collect();
            for (name, loc) in &refs {
                let key = format!("{KEY_PREFIX}{}", name);
                edges.references.push(Anchor { key, range: loc.range });
            }
            let count = refs.len();
            self.java_refs.insert(doc.path.clone(), refs);
            self.java_files += 1;
            self.total_refs += count;
            // Milestone summary every 500 Java files, avoiding per-file spam.
            if self.java_files % 500 == 0 {
                host::log(
                    LogLevel::Info,
                    &format!(
                        "sqltoy-navigator: indexed {} java files ({} refs) + {} xml files ({} defs) so far",
                        self.java_files, self.total_refs, self.xml_files, self.total_defs,
                    ),
                );
            }
        } else if is_sqltoy_xml(&doc.path, &doc.text) {
            let defs = parse_xml(&doc.text);
            let n = defs.defs.len();
            for d in &defs.defs {
                edges.definitions.push(Anchor { key: format!("{KEY_PREFIX}{}", d.name), range: d.range });
            }
            self.xml_defs.insert(doc.path.clone(), defs.defs);
            self.xml_files += 1;
            self.total_defs += n;
        } else if doc.path.ends_with(".xml") {
            // A file that stopped being a SqlToy XML must not stay in the map.
            self.xml_defs.remove(&doc.path);
        }
        if !edges.definitions.is_empty() || !edges.references.is_empty() {
            host::log(
                LogLevel::Debug,
                &format!(
                    "sqltoy-navigator: indexed {} → {} defs, {} refs ({} markers)",
                    doc.path,
                    edges.definitions.len(),
                    edges.references.len(),
                    edges.markers.len()
                ),
            );
        }
        edges
    }
}

impl Providers for Navigator {
    /// Go to Definition on a sqlId string: its `<sql id>` in the XML.
    /// When the cursor is on an XML `<sql id>`, jump to a Java use site instead.
    fn definition(&mut self, doc: &Document, at: Position) -> Vec<Location> {
        host::log(LogLevel::Debug, &format!("sqltoy-navigator: definition called for {} at {:?}", doc.path, at));
        let Some(project) = project_of(&doc.path) else { return Vec::new() };
        if doc.path.ends_with(".sql.xml") && doc.text.contains("<sqltoy") {
            let defs = parse_xml(&doc.text).defs;
            let Some(d) = defs.iter().find(|d| contains(d.range, at)) else { return Vec::new() };
            // The indexer's java_refs cover the common case without a host
            // search (which can blow the 500 ms edit-path budget).
            let root = project.root().ok();
            if let Some(loc) = self.cached_ref(&doc.path, root.as_deref(), &d.name) {
                return vec![loc];
            }
            // Module first (fast), then project-wide as a fallback. The
            // pattern anchors on a `…BySql(` call so unrelated string
            // literals with the same text never match.
            for include in [vec![module_java_glob(&doc.path)], vec!["**/*.java".to_owned()]] {
                let query = TextQuery {
                    pattern: format!(r#"BySql\(\s*["']{}["']"#, regex_escape(&d.name)),
                    regex: true,
                    case_sensitive: true,
                    include,
                    ..Default::default()
                };
                if let Ok(found) = project.search_text(&query, 1)
                    && let Some(m) = found.matches.first()
                {
                    return vec![m.location.clone()];
                }
            }
            return Vec::new();
        }
        let Some(r) = Self::ref_at(doc, at) else { return Vec::new() };
        self.xml_def_for(&project, &r.name, Some(&doc.path)).into_iter().collect()
    }

    /// Gutter arrows: on a Java reference, to its XML definition; on an XML
    /// `<sql id>` line, to a Java use site.
    fn line_markers(&mut self, doc: &Document) -> Vec<LineMarker> {
        // No host access here anymore: XML markers come from the indexer's
        // java_refs cache; nothing needs the project on this path.
        host::log(
            LogLevel::Debug,
            &format!(
                "sqltoy-navigator: line_markers called for {} (language: {}, len: {}, sqltoy: {}, ends: {})",
                doc.path,
                doc.language,
                doc.text.len(),
                doc.text.contains("<sqltoy"),
                doc.path.ends_with(".sql.xml")
            ),
        );
        let mut out: Vec<LineMarker> = Vec::new();
        if doc.path.ends_with(".sql.xml") && doc.text.contains("<sqltoy") {
            let defs = parse_xml(&doc.text).defs;
            host::log(
                LogLevel::Debug,
                &format!("sqltoy-navigator: XML markers for {} → {} defs", doc.path, defs.len()),
            );
            // Look up use sites from the refs the indexer already collected
            // (java_refs), not a project-wide text search: one 66-id regex
            // over ~11 000 files blew the 500 ms edit-path budget and the
            // whole plugin was restarted as "crashed". The cached refs are
            // exactly the `…BySql("id")` call sites the search would find.
            let root = project_of(&doc.path).and_then(|p| p.root().ok());
            for d in &defs {
                let Some(loc) = self.cached_ref(&doc.path, root.as_deref(), &d.name) else { continue };
                if out.iter().any(|x| x.line == d.range.start.line) {
                    continue;
                }
                out.push(LineMarker {
                    line: d.range.start.line,
                    icon: Some("implemented".into()),
                    tooltip: format!("Go to a SqlToy call using \"{}\"", d.name),
                    target: Some(loc),
                });
            }

            host::log(LogLevel::Debug, &format!("sqltoy-navigator: returning {} markers for {}", out.len(), doc.path));
        }
        out.sort_by_key(|m| m.line);
        out
    }

    /// sqlId completion inside a `…BySql("` call: every id defined in the
    /// project's SqlToy XML files.
    fn completion(&mut self, doc: &Document, at: Position, _trigger: Option<&str>) -> Vec<CompletionItem> {
        if !doc.language.eq_ignore_ascii_case("java") {
            return Vec::new();
        }
        let Some((typed, replace_end)) = Self::typed_in_call(doc, at) else { return Vec::new() };
        let root = project_of(&doc.path).and_then(|p| p.root().ok());
        let mut ids: Vec<String> = if self.xml_defs.is_empty() {
            // Before the first index pass has seen any XML, ask the host.
            let Some(project) = project_of(&doc.path) else { return Vec::new() };
            let query = TextQuery {
                pattern: r#"<sql\s+id\s*=\s*["'][^"']+["']"#.to_owned(),
                regex: true,
                case_sensitive: true,
                include: vec!["**/*.sql.xml".into()],
                ..Default::default()
            };
            let Ok(found) = project.search_text(&query, MAX_COMPLETIONS) else { return Vec::new() };
            found.matches.iter().filter_map(|m| extract_xml_id(&m.line)).collect()
        } else {
            // Every definition the indexer has seen — no host search, no
            // MAX_COMPLETIONS truncation on large projects.
            self.xml_defs
                .iter()
                .filter(|(path, _)| root.as_deref().is_none_or(|r| path.starts_with(r)))
                .flat_map(|(_, defs)| defs.iter().map(|d| d.name.clone()))
                .collect()
        };
        ids.retain(|id| id.starts_with(&typed));
        ids.sort();
        ids.dedup();
        let start = Position::new(at.line, at.character - typed.encode_utf16().count() as u32);
        ids.into_iter()
            .map(|id| CompletionItem {
                replace: Some(Range::new(start, replace_end)),
                ..CompletionItem::new(&id, CompletionKind::Value)
            })
            .collect()
    }
}

/// `<sql id="…">` on a search-result line → the id value.
fn extract_xml_id(line: &str) -> Option<String> {
    let i = line.find("id=")? + 3;
    let rest = &line[i..];
    let start = rest.find(['"', '\''])? + 1;
    let rest = &rest[start..];
    let end = rest.find(['"', '\''])?;
    let id = &rest[..end];
    (!id.is_empty()).then(|| id.to_owned())
}

/// Diagnostics for the open Java file: a sqlId that matches no XML definition
/// is an error. (A document over the provider budget reports nothing.)
impl openidea_plugin::diagnostics::DiagnosticsProvider for Navigator {
    fn diagnostics(&mut self, doc: &Document) -> Vec<Diagnostic> {
        if !doc.language.eq_ignore_ascii_case("java") {
            return Vec::new();
        }
        let Some(project) = project_of(&doc.path) else { return Vec::new() };
        let Ok(root) = project.root() else { return Vec::new() };
        let mut seen = std::collections::BTreeSet::new();
        let mut missing: Vec<SqlIdRef> = Vec::new();
        let mut unverified: Vec<SqlIdRef> = Vec::new();
        for r in parse_java(&doc.text) {
            if !seen.insert(r.name.clone()) {
                continue;
            }
            if self.indexed_def(&r.name, Some(&doc.path), Some(&root)).is_some() {
                continue;
            }
            match self.exists_index.get(&root).and_then(|c| c.get(&r.name)) {
                Some((at, true)) if at.elapsed() < CACHE_TTL => {}
                Some((at, false)) if at.elapsed() < CACHE_TTL => missing.push(r),
                _ => unverified.push(r),
            }
        }
        // Ids the document index has not seen yet (index pass still running,
        // or truly missing) get ONE host search for the whole document — not
        // one per id: N sequential searches over the project blew the 500 ms
        // edit-path budget on large multi-module projects and the host
        // restarted the plugin as "crashed".
        if !unverified.is_empty()
            && let Some(found) = self.search_defined(&project, &unverified)
        {
            let cache = self.exists_index.entry(root).or_default();
            let now = Instant::now();
            for r in unverified {
                let ok = found.contains(&r.name);
                cache.insert(r.name.clone(), (now, ok));
                if !ok {
                    missing.push(r);
                }
            }
        }
        missing.sort_by_key(|r| (r.range.start.line, r.range.start.character));
        missing
            .into_iter()
            .map(|r| {
                Diagnostic::new(
                    r.range,
                    Severity::Error,
                    format!(
                        "SqlToy sqlId \"{}\" is not defined in any *.sql.xml file",
                        r.name
                    ),
                )
            })
            .collect()
    }
}

impl Plugin for Navigator {
    fn run_command(&mut self, id: &str, ctx: &Invocation, _arg: Option<&str>) -> Result<Option<String>, Error> {
        host::log(LogLevel::Debug, &format!("sqltoy-navigator: command {id} invoked"));
        let result = if id == "goto-xml" {
            self.goto_xml(ctx)
        } else if id == "find-usages" {
            self.find_usages(ctx)
        } else {
            Err(Error::NotFound(format!("command {id}")))
        };
        host::log(LogLevel::Debug, &format!("sqltoy-navigator: command {id} → {:?}", result.as_ref().map(|r| r.is_some())));
        result
    }
}

impl Navigator {
    /// Assembles a provider-style `Document` from the focused editor.
    fn editor_doc(editor: &openidea_plugin::host::TextEditor) -> Result<Document, Error> {
        let d = editor.document().map_err(|e| Error::Failed(format!("No document: {e:?}")))?;
        Ok(Document {
            path: editor.path(),
            language: editor.language(),
            version: d.version,
            text: d.text,
        })
    }

    /// Go to XML SQL Definition: the `<sql id>` under the caret.
    fn goto_xml(&mut self, ctx: &Invocation) -> Result<Option<String>, Error> {
        let Some(editor) = ctx.editor() else { return Err(Error::Failed("No focused editor".into())) };
        let doc = Self::editor_doc(&editor)?;
        let Some(sel) = editor.selections().ok().and_then(|s| s.first().cloned()) else {
            return Err(Error::Failed("No caret".into()));
        };
        let Some(r) = Self::ref_at(&doc, sel.start) else {
            return Err(Error::Failed("The caret is not on a sqlId string".into()));
        };
        let Some(project) = project_of(&doc.path) else { return Err(Error::Failed("No project".into())) };
        match self.xml_def_for(&project, &r.name, Some(&doc.path)) {
            Some(loc) => {
                host::open_location(&loc.path, loc.range.start.line, loc.range.start.character)
                    .map_err(|e| Error::Failed(format!("Open failed: {e:?}")))?;
                Ok(None)
            }
            None => Err(Error::Failed(format!("No XML definition found for \"{}\"", r.name))),
        }
    }

    /// Find Java Usages: every `…Sql("id", …)` call of the `<sql id>` under
    /// the caret. One hit jumps straight there; several are listed.
    fn find_usages(&mut self, ctx: &Invocation) -> Result<Option<String>, Error> {
        let Some(editor) = ctx.editor() else { return Err(Error::Failed("No focused editor".into())) };
        let doc = Self::editor_doc(&editor)?;
        let Some(sel) = editor.selections().ok().and_then(|s| s.first().cloned()) else {
            return Err(Error::Failed("No caret".into()));
        };
        if doc.path.ends_with(".java") {
            // Reverse direction: from the Java sqlId to its XML — reuse goto logic.
            let Some(r) = Self::ref_at(&doc, sel.start) else {
                return Err(Error::Failed("The caret is not on a sqlId string".into()));
            };
            let Some(project) = project_of(&doc.path) else { return Err(Error::Failed("No project".into())) };
            match self.xml_def_for(&project, &r.name, Some(&doc.path)) {
                Some(loc) => {
                    host::open_location(&loc.path, loc.range.start.line, loc.range.start.character)
                        .map_err(|e| Error::Failed(format!("Open failed: {e:?}")))?;
                    Ok(None)
                }
                None => Err(Error::Failed(format!("No XML definition found for \"{}\"", r.name))),
            }
        } else {
            // Forward-reverse: from the XML `<sql id>` to Java use sites.
            let Some(project) = project_of(&doc.path) else { return Err(Error::Failed("No project".into())) };
            let defs = parse_xml(&doc.text).defs;
            let Some(d) = defs.iter().find(|d| contains(d.range, sel.start)) else {
                return Err(Error::Failed("The caret is not on a <sql id> attribute".into()));
            };
            let query = TextQuery {
                // Anchored on `BySql(` so only real DAO calls match.
                pattern: format!(r#"BySql\(\s*["']{}["']"#, regex_escape(&d.name)),
                regex: true,
                case_sensitive: true,
                include: vec![module_java_glob(&doc.path)],
                ..Default::default()
            };
            let found = project.search_text(&query, 100).map_err(|e| Error::Failed(format!("Search failed: {e:?}")))?;
            let mut hits: Vec<_> = found
                .matches
                .into_iter()
                .filter(|m| extract_by_sql_id(&m.line).as_deref() == Some(d.name.as_str()))
                .collect();
            // Fall back to a project-wide search when the module has no hits.
            if hits.is_empty() {
                let query = TextQuery {
                    pattern: format!(r#"BySql\(\s*["']{}["']"#, regex_escape(&d.name)),
                    regex: true,
                    case_sensitive: true,
                    include: vec!["**/*.java".into()],
                    ..Default::default()
                };
                if let Ok(found) = project.search_text(&query, 100) {
                    hits = found
                        .matches
                        .into_iter()
                        .filter(|m| extract_by_sql_id(&m.line).as_deref() == Some(d.name.as_str()))
                        .collect();
                }
            }
            match hits.len() {
                0 => Err(Error::Failed(format!("No Java usage found for \"{}\"", d.name))),
                1 => {
                    let m = &hits[0];
                    host::open_location(&m.location.path, m.location.range.start.line, m.location.range.start.character)
                        .map_err(|e| Error::Failed(format!("Open failed: {e:?}")))?;
                    Ok(None)
                }
                _ => {
                    let m = &hits[0];
                    host::open_location(&m.location.path, m.location.range.start.line, m.location.range.start.character)
                        .map_err(|e| Error::Failed(format!("Open failed: {e:?}")))?;
                    let other: Vec<String> = hits[1..]
                        .iter()
                        .map(|m| {
                            let name = m.location.path.rsplit(['/', '\\']).next().unwrap_or(&m.location.path);
                            format!("{}:{} ({})", name, m.location.range.start.line + 1, m.location.path)
                        })
                        .collect();
                    host::notify(
                        NotificationLevel::Info,
                        "SqlToy Navigator",
                        &format!(
                            "{} total usages of \"{}\"; jumped to the first. Others:\n{}",
                            hits.len(),
                            d.name,
                            other.join("\n")
                        ),
                    );
                    Ok(None)
                }
            }
        }
    }
}

register_plugin!(Navigator, providers, indexing, diagnostics);

#[cfg(test)]
mod tests {
    use super::*;
    use openidea_plugin::indexing::Document as IndexDoc;
    use openidea_plugin::mock::MockHost;
    use openidea_plugin::{TextMatch, TextSearch};

    const XML: &str = concat!(
        "<?xml version=\"1.0\" encoding=\"utf-8\"?>\n",
        "<sqltoy xmlns=\"http://www.sagframe.com/schema/sqltoy\">\n",
        "    <sql id=\"app_order_list\">\n",
        "        <value><![CDATA[select * from orders where id = :orderId]]></value>\n",
        "    </sql>\n",
        "    <sql id=\"\"></sql>\n",
        "</sqltoy>\n"
    );

    const JAVA: &str = concat!(
        "package com.acme;\n",
        "\n",
        "public class OrderService {\n",
        "    // findBySql(\"in_a_comment\") must not count\n",
        "    private static final String S = \"also_a_string_BySql(\";\n",
        "\n",
        "    public void load() {\n",
        "        List<Order> orders = sqlToyLazyDao.findBySql(\"app_order_list\", param);\n",
        "        Order o = sqlToyLazyDao.getBySql(\"app_order_list\", param);\n",
        "        sqlToyLazyDao.updateBySql(\"missing_id\", param);\n",
        "        sqlToyLazyDao.executeSql(\"app_order_delete\", param);\n",
        "    }\n",
        "}\n"
    );

    #[test]
    fn parses_xml_defs() {
        let xml = parse_xml(XML);
        assert_eq!(xml.defs.len(), 1);
        assert_eq!(xml.defs[0].name, "app_order_list");
        assert_eq!(xml.defs[0].range, Range::new(Position::new(2, 13), Position::new(2, 27)));
    }

    #[test]
    fn parses_java_refs_and_skips_strings_and_comments() {
        let refs = parse_java(JAVA);
        assert_eq!(
            refs.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
            ["app_order_list", "app_order_list", "missing_id", "app_order_delete"]
        );
        // The first reference covers exactly the id text (quotes excluded).
        assert_eq!(refs[0].range, Range::new(Position::new(7, 54), Position::new(7, 68)));
    }

    #[test]
    fn indexes_both_sides() {
        let _mock = MockHost::install();
        let mut nav = Navigator::default();
        let edges = nav.index(&IndexDoc {
            path: "/p/com/acme/sqltoy-order.sql.xml".into(),
            text: XML.into(),
            symbols: vec![],
        });
        assert_eq!(edges.definitions.len(), 1);
        assert_eq!(edges.definitions[0].key, "sqltoy#app_order_list");
        assert!(edges.references.is_empty());

        let edges = nav.index(&IndexDoc {
            path: "/p/com/acme/OrderService.java".into(),
            text: JAVA.into(),
            symbols: vec![],
        });
        assert_eq!(edges.references.len(), 4);
        assert!(edges.markers.is_empty());
        assert_eq!(edges.references[0].key, "sqltoy#app_order_list");
    }

    #[test]
    fn extracts_ids_from_search_lines() {
        assert_eq!(
            extract_by_sql_id("        List<Order> orders = sqlToyLazyDao.findBySql(\"app_order_list\", param);"),
            Some("app_order_list".into())
        );
        assert_eq!(extract_xml_id("    <sql id=\"app_order_list\">"), Some("app_order_list".into()));
        assert_eq!(extract_xml_id("    <value>no id here</value>"), None);
    }

    #[test]
    fn parse_java_handles_multi_arg_calls() {
        let text = r#"sqlToyLazyDao.findPageBySql(pageModel, "app_order_list", param);"#;
        let refs = parse_java(text);
        assert_eq!(refs.len(), 1);
        assert_eq!(refs[0].name, "app_order_list");
    }

    #[test]
    fn parse_java_skips_strings_and_comments() {
        let text = r#"
            String s = "findBySql(\"in_string\")";
            // findBySql("in_comment")
            sqlToyLazyDao.findBySql("real_id", param);
        "#;
        let refs = parse_java(text);
        assert_eq!(refs.len(), 1);
        assert_eq!(refs[0].name, "real_id");
    }

    #[test]
    fn parse_java_open_finds_unclosed_string() {
        let text = r#"sqlToyLazyDao.findBySql("app_"#;
        let refs = parse_java_open(text, text.len());
        assert_eq!(refs.len(), 1);
        assert_eq!(refs[0].name, "app_");
    }

    #[test]
    fn typed_in_call_works_on_closed_and_open_literals() {
        // Closed literal, caret inside the id: returns the typed prefix.
        let text = "sqlToyLazyDao.findBySql(\"app_order_list\", param);";
        let at = text.find("app_order_list").unwrap() + 3; // inside "app"
        let doc = Document {
            path: "/p/OrderService.java".into(),
            language: "java".into(),
            version: 0,
            text: text.into(),
        };
        let pos = position(text, at);
        // The completion must replace the whole id, not only the prefix typed.
        let id_end = text.find("app_order_list").unwrap() + "app_order_list".len();
        assert_eq!(
            Navigator::typed_in_call(&doc, pos),
            Some(("app".into(), position(text, id_end)))
        );

        // Open literal, caret at the end of the id being typed.
        let text = "sqlToyLazyDao.findBySql(\"app_";
        let doc = Document {
            path: "/p/OrderService.java".into(),
            language: "java".into(),
            version: 0,
            text: text.into(),
        };
        let pos = position(text, text.len());
        assert_eq!(
            Navigator::typed_in_call(&doc, pos),
            Some(("app_".into(), pos))
        );
    }

    #[test]
    fn completion_replaces_the_whole_closed_sql_id() {
        let mock = MockHost::install();
        mock.set_project_root(Some("/p"));
        mock.on_search(|_, _| {
            Ok(TextSearch {
                matches: vec![TextMatch {
                    location: Location {
                        path: "/p/src/main/resources/orders.sql.xml".into(),
                        range: Range::new(Position::new(2, 13), Position::new(2, 27)),
                    },
                    line: "<sql id=\"app_order_list\">".into(),
                }],
                limit_hit: false,
            })
        });
        // Caret in the middle of an already-closed id.
        let text = "dao.findBySql(\"app_order_list\", params);";
        let id_start = text.find("app_order_list").unwrap();
        let doc = Document {
            path: "/p/src/main/java/OrderService.java".into(),
            language: "java".into(),
            version: 0,
            text: text.into(),
        };
        let items = Navigator::default().completion(&doc, position(text, id_start + 4), None);
        assert_eq!(items.len(), 1);
        let replace = items[0].replace.unwrap();
        assert_eq!(replace.start, position(text, id_start));
        assert_eq!(replace.end, position(text, id_start + "app_order_list".len()));
    }

    #[test]
    fn xml_arrow_prefers_the_current_module() {
        let _mock = MockHost::install();
        let mut nav = Navigator::default();
        // The same local sqlId is used in two modules; BTreeMap order would
        // pick a-module's caller, the arrow must stay in z-module.
        nav.index(&IndexDoc { path: "/p/a-module/src/main/java/OtherService.java".into(), text: JAVA.into(), symbols: vec![] });
        nav.index(&IndexDoc { path: "/p/z-module/src/main/java/OrderService.java".into(), text: JAVA.into(), symbols: vec![] });
        let doc = Document {
            path: "/p/z-module/src/main/resources/orders.sql.xml".into(),
            language: "xml".into(),
            version: 0,
            text: XML.into(),
        };
        let markers = nav.line_markers(&doc);
        assert_eq!(markers.len(), 1);
        let target = markers[0].target.as_ref().unwrap();
        assert_eq!(target.path, "/p/z-module/src/main/java/OrderService.java");
    }

    #[test]
    fn extract_by_sql_id_ignores_unrelated_strings() {
        assert_eq!(extract_by_sql_id("String s = \"app_order_list\";"), None);
        assert_eq!(
            extract_by_sql_id("sqlToyLazyDao.findBySql(\"app_order_list\", p);"),
            Some("app_order_list".into())
        );
    }

    #[test]
    fn line_markers_serve_xml_from_indexer_cache_without_search() {
        // host::log needs a mock host installed even though nothing else does.
        let _mock = MockHost::install();
        // The indexer has seen the Java file (java_refs filled)…
        let mut nav = Navigator::default();
        nav.index(&IndexDoc { path: "/p/OrderService.java".into(), text: JAVA.into(), symbols: vec![] });

        // …so line_markers on the XML side answers from that cache: no host
        // project, no search — the search variant blew the 500 ms edit-path
        // budget on large projects and restarted the plugin as "crashed".
        let doc = Document {
            path: "/p/com/acme/sqltoy-order.sql.xml".into(),
            language: "xml".into(),
            version: 0,
            text: XML.into(),
        };
        let markers = nav.line_markers(&doc);
        // `app_order_list` is used in JAVA; the marker targets the Java line.
        assert_eq!(markers.len(), 1);
        assert_eq!(markers[0].line, parse_xml(XML).defs[0].range.start.line);
        let target = markers[0].target.as_ref().unwrap();
        assert_eq!(target.path, "/p/OrderService.java");
    }

    #[test]
    fn skips_array_literals_when_first_arg_is_a_variable() {
        // sqlId comes in via a variable; the array initializer's string
        // elements must not be mistaken for the sqlId (this used to warn on
        // "loginTime").
        let text = "executeSql(passwdErrSql, new String[] { \"username\", \"loginTime\" }, new Object[] { username, new Date() });";
        let refs = parse_java(text);
        assert!(refs.is_empty());

        // Same shape still resolves a literal sqlId that follows the array.
        let text = "findBySql(\"app_order_list\", new String[] { \"username\" });";
        let refs = parse_java(text);
        assert_eq!(refs.len(), 1);
        assert_eq!(refs[0].name, "app_order_list");
    }

    #[test]
    fn skips_build_artifact_paths() {
        let _mock = MockHost::install();
        let mut nav = Navigator::default();
        // Build artifacts and VCS internals are skipped entirely.
        for skip in &[
            "/p/target/classes/Foo.class",
            "/p/build/out/Bar.java",
            "/p/node_modules/baz/dist/qux.xml",
            "/p/.git/hooks/pre-commit",
            "/p/dist/bundle.js",
            "/p/out/compiled.ts",
        ] {
            let edges = nav.index(&IndexDoc { path: (*skip).into(), text: JAVA.into(), symbols: vec![] });
            assert!(edges.references.is_empty(), "should skip {skip}");
            assert!(edges.definitions.is_empty(), "should skip {skip}");
        }
        // Counters stay at zero.
        assert_eq!(nav.java_files, 0);
        assert_eq!(nav.xml_files, 0);
        assert_eq!(nav.total_refs, 0);
        assert_eq!(nav.total_defs, 0);
    }

    #[test]
    fn source_paths_are_not_skipped() {
        let _mock = MockHost::install();
        let mut nav = Navigator::default();
        let edges = nav.index(&IndexDoc { path: "/p/src/main/java/Foo.java".into(), text: JAVA.into(), symbols: vec![] });
        assert!(!edges.references.is_empty());
        assert_eq!(nav.java_files, 1);
    }

    #[test]
    fn index_counters_increment_across_files() {
        let _mock = MockHost::install();
        let mut nav = Navigator::default();
        nav.index(&IndexDoc { path: "/p/Foo.java".into(), text: JAVA.into(), symbols: vec![] });
        nav.index(&IndexDoc { path: "/p/Bar.java".into(), text: JAVA.into(), symbols: vec![] });
        nav.index(&IndexDoc { path: "/p/orders.sql.xml".into(), text: XML.into(), symbols: vec![] });
        assert_eq!(nav.java_files, 2);
        assert_eq!(nav.xml_files, 1);
        assert_eq!(nav.total_refs, 8);
        assert_eq!(nav.total_defs, 1);
    }

    #[test]
    fn indexed_def_prefers_the_source_module() {
        let _mock = MockHost::install();
        let mut nav = Navigator::default();
        nav.index(&IndexDoc {
            path: "/p/a-module/src/main/resources/orders.sql.xml".into(),
            text: XML.into(),
            symbols: vec![],
        });
        nav.index(&IndexDoc {
            path: "/p/z-module/src/main/resources/orders.sql.xml".into(),
            text: XML.into(),
            symbols: vec![],
        });
        let hit = nav
            .indexed_def(
                "app_order_list",
                Some("/p/z-module/src/main/java/OrderService.java"),
                Some("/p"),
            )
            .unwrap();
        assert_eq!(hit.path, "/p/z-module/src/main/resources/orders.sql.xml");
    }

    #[test]
    fn index_forgets_xml_that_is_no_longer_sqltoy() {
        let _mock = MockHost::install();
        let mut nav = Navigator::default();
        let path = "/p/orders.sql.xml";
        nav.index(&IndexDoc { path: path.into(), text: XML.into(), symbols: vec![] });
        assert!(nav.indexed_def("app_order_list", None, None).is_some());
        let edges = nav.index(&IndexDoc { path: path.into(), text: "<root/>".into(), symbols: vec![] });
        assert!(edges.definitions.is_empty());
        assert!(nav.indexed_def("app_order_list", None, None).is_none());
    }

    #[test]
    fn diagnostics_use_indexed_defs_without_search() {
        let mock = MockHost::install();
        mock.set_project_root(Some("/p"));
        mock.on_search(|_, _| panic!("search must not run"));
        let mut nav = Navigator::default();
        nav.index(&IndexDoc {
            path: "/p/mod/src/main/resources/orders.sql.xml".into(),
            text: XML.into(),
            symbols: vec![],
        });
        let doc = Document {
            path: "/p/mod/src/main/java/OrderService.java".into(),
            language: "java".into(),
            version: 0,
            text: "dao.findBySql(\"app_order_list\", params);".into(),
        };
        let diags = openidea_plugin::diagnostics::DiagnosticsProvider::diagnostics(&mut nav, &doc);
        assert!(diags.is_empty());
    }

    #[test]
    fn diagnostics_batch_unknown_ids_into_one_search() {
        let mock = MockHost::install();
        mock.set_project_root(Some("/p"));
        let calls = std::rc::Rc::new(std::cell::Cell::new(0u32));
        let c2 = calls.clone();
        mock.on_search(move |q, _| {
            c2.set(c2.get() + 1);
            // One batched query must mention every unverified id.
            for id in ["app_order_list", "missing_id", "app_order_delete"] {
                assert!(q.pattern.contains(id), "{} missing from {}", id, q.pattern);
            }
            Ok(TextSearch {
                matches: vec![TextMatch {
                    location: Location {
                        path: "/p/mod/src/main/resources/orders.sql.xml".into(),
                        range: Range::new(Position::new(2, 13), Position::new(2, 27)),
                    },
                    line: "<sql id=\"app_order_list\">".into(),
                }],
                limit_hit: false,
            })
        });
        let mut nav = Navigator::default();
        let doc = Document {
            path: "/p/mod/src/main/java/OrderService.java".into(),
            language: "java".into(),
            version: 0,
            text: JAVA.into(),
        };
        let diags = openidea_plugin::diagnostics::DiagnosticsProvider::diagnostics(&mut nav, &doc);
        // Three unique ids, ONE search — not one per id.
        assert_eq!(calls.get(), 1);
        let msgs: Vec<&str> = diags.iter().map(|d| d.message.as_str()).collect();
        assert_eq!(msgs.len(), 2);
        assert!(msgs.iter().any(|m| m.contains("missing_id")));
        assert!(msgs.iter().any(|m| m.contains("app_order_delete")));
        // The 30 s cache answers a repeat call without another search.
        let _ = openidea_plugin::diagnostics::DiagnosticsProvider::diagnostics(&mut nav, &doc);
        assert_eq!(calls.get(), 1);
    }

    #[test]
    fn diagnostics_report_nothing_when_the_batch_search_fails() {
        let mock = MockHost::install();
        mock.set_project_root(Some("/p"));
        mock.on_search(|_, _| Err(Error::Failed("search failed".into())));
        let mut nav = Navigator::default();
        let doc = Document {
            path: "/p/mod/src/main/java/OrderService.java".into(),
            language: "java".into(),
            version: 0,
            text: JAVA.into(),
        };
        let diags = openidea_plugin::diagnostics::DiagnosticsProvider::diagnostics(&mut nav, &doc);
        assert!(diags.is_empty());
    }

    #[test]
    fn completion_serves_ids_from_indexer_without_search() {
        let mock = MockHost::install();
        mock.set_project_root(Some("/p"));
        mock.on_search(|_, _| panic!("search must not run"));
        let mut nav = Navigator::default();
        nav.index(&IndexDoc {
            path: "/p/mod/src/main/resources/orders.sql.xml".into(),
            text: XML.into(),
            symbols: vec![],
        });
        let text = "dao.findBySql(\"app_\", params);";
        let doc = Document {
            path: "/p/mod/src/main/java/OrderService.java".into(),
            language: "java".into(),
            version: 0,
            text: text.into(),
        };
        let at = position(text, text.find("app_").unwrap() + "app_".len());
        let items = nav.completion(&doc, at, None);
        assert_eq!(items.iter().map(|i| i.label.as_str()).collect::<Vec<_>>(), ["app_order_list"]);
    }
}
