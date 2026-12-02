#!/usr/bin/env python3
"""Resolve the placeholder links `href="bp:LABEL"` of the home pages to blueprint anchors.

Usage:
    python3 script/resolve_blueprint_links.py SITE_DIR

SITE_DIR is the assembled site (`site/`): the pages of `home_page/` at its top level and the
web version of the blueprint in `SITE_DIR/blueprint/`.

The web blueprint (plasTeX / leanblueprint) gives every labelled statement the anchor
`id="LABEL"` (for instance `<div class="theorem_thmwrapper ..." id="thm:main">`), in one of
the chapter files `SITE_DIR/blueprint/*.html`. This script

1. scans `SITE_DIR/blueprint/*.html` for `id="..."` attributes and records, for every id, the
   file that contains it (chapter files are preferred to `dep_graph_document.html`, whose ids
   are those of the graph and of its pop-ups);
2. rewrites, in every `SITE_DIR/*.html` (top level only), each `href="bp:LABEL"` to
   `href="blueprint/<file>.html#<anchor>"`;
3. turns an unresolved label into `href="blueprint/"` with the class `bp-unresolved` and
   lists it on stderr;
4. if the blueprint was built with one dependency graph per chapter (`dep_by=chapter`: files
   `dep_graph_chapter_N.html`, no `dep_graph_document.html`), rewrites the links
   `href="blueprint/dep_graph_document.html"` to `href="blueprint/index.html"`, whose table
   of contents links to the graph of every chapter.

The exit code is 0 also when labels are unresolved (the pages stay usable); it is 2 only for a
wrong invocation. Standard library only.
"""
import html
import re
import sys
from pathlib import Path
from urllib.parse import quote

ID_RE = re.compile(r'''\bid\s*=\s*(?:"([^"]*)"|'([^']*)')''')
A_TAG_RE = re.compile(r'<a\b[^>]*>', re.IGNORECASE | re.DOTALL)
HREF_BP_RE = re.compile(r'''\bhref\s*=\s*(?:"bp:([^"]*)"|'bp:([^']*)')''', re.IGNORECASE)
CLASS_RE = re.compile(r'''\bclass\s*=\s*(?:"([^"]*)"|'([^']*)')''', re.IGNORECASE)


def collect_anchors(bp_dir: Path) -> dict:
    """Map every anchor id of the blueprint to the name of the file that defines it."""
    files = sorted(bp_dir.glob('*.html'))
    # chapter files first, the dependency graph last: its ids must not shadow the statements
    files.sort(key=lambda f: (f.name.startswith('dep_graph'), f.name))
    anchors = {}
    for f in files:
        try:
            text = f.read_text(encoding='utf-8', errors='replace')
        except OSError as e:
            print(f'resolve_blueprint_links: cannot read {f}: {e}', file=sys.stderr)
            continue
        for m in ID_RE.finditer(text):
            ident = html.unescape(m.group(1) if m.group(1) is not None else m.group(2))
            anchors.setdefault(ident, f.name)
    return anchors


DEP_GRAPH_RE = re.compile(r'''\bhref\s*=\s*(["'])blueprint/dep_graph_document\.html\1''', re.IGNORECASE)


def resolve_page(page: Path, anchors: dict, dep_graph_by_chapter: bool = False):
    """Rewrite one page in place. Returns (number of resolved links, list of unresolved labels)."""
    text = page.read_text(encoding='utf-8')
    if dep_graph_by_chapter:
        text, n_dep = DEP_GRAPH_RE.subn('href="blueprint/index.html"', text)
        if n_dep:
            page.write_text(text, encoding='utf-8')
            print(f'{page.name}: {n_dep} links to blueprint/dep_graph_document.html (not built: '
                  f'one graph per chapter) now point to blueprint/index.html')
    resolved, unresolved = 0, []

    def fix_tag(tag_match):
        nonlocal resolved
        tag = tag_match.group(0)
        m = HREF_BP_RE.search(tag)
        if not m:
            return tag
        label = html.unescape(m.group(1) if m.group(1) is not None else m.group(2)).strip()
        target = anchors.get(label)
        if target is not None:
            resolved += 1
            # ':' and '-' are legal in a fragment; quote() keeps them and escapes the rest
            new_href = f'href="blueprint/{target}#{quote(label, safe=":-._~")}"'
            return tag[:m.start()] + new_href + tag[m.end():]
        unresolved.append(label)
        tag = tag[:m.start()] + 'href="blueprint/"' + tag[m.end():]
        c = CLASS_RE.search(tag)
        if c:
            classes = c.group(1) if c.group(1) is not None else c.group(2)
            if 'bp-unresolved' not in classes.split():
                tag = tag[:c.start()] + f'class="{(classes + " bp-unresolved").strip()}"' + tag[c.end():]
        else:
            tag = tag[:2] + ' class="bp-unresolved"' + tag[2:]
        if 'data-bp-label=' not in tag:
            tag = tag[:2] + f' data-bp-label="{html.escape(label, quote=True)}"' + tag[2:]
        return tag

    new_text = A_TAG_RE.sub(fix_tag, text)
    if new_text != text:
        page.write_text(new_text, encoding='utf-8')
    return resolved, unresolved


def main(argv):
    if len(argv) != 2 or argv[1] in ('-h', '--help'):
        print(__doc__.strip(), file=sys.stderr)
        return 2
    site = Path(argv[1])
    bp_dir = site / 'blueprint'
    if not site.is_dir():
        print(f'resolve_blueprint_links: {site} is not a directory', file=sys.stderr)
        return 2
    anchors = collect_anchors(bp_dir) if bp_dir.is_dir() else {}
    if not anchors:
        print(f'resolve_blueprint_links: no anchors found in {bp_dir} (is the blueprint built?)',
              file=sys.stderr)
    by_chapter = (bp_dir.is_dir() and not (bp_dir / 'dep_graph_document.html').exists()
                  and any(bp_dir.glob('dep_graph_chapter_*.html')))
    total_resolved, all_unresolved = 0, {}
    for page in sorted(site.glob('*.html')):
        resolved, unresolved = resolve_page(page, anchors, by_chapter)
        total_resolved += resolved
        if resolved or unresolved:
            print(f'{page.name}: {resolved} blueprint links resolved, {len(unresolved)} unresolved')
        for label in unresolved:
            all_unresolved.setdefault(label, set()).add(page.name)
    if all_unresolved:
        print(f'resolve_blueprint_links: {len(all_unresolved)} unresolved labels '
              f'(linked to blueprint/ with class "bp-unresolved"):', file=sys.stderr)
        for label in sorted(all_unresolved):
            print(f'  bp:{label}  ({", ".join(sorted(all_unresolved[label]))})', file=sys.stderr)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
