#!/usr/bin/env python3
"""Make the links "Lean" of the web blueprint work without the API documentation.

Usage:
    python3 script/make_decl_index.py SITE_DIR BLOB_URL

The web blueprint links every Lean declaration to `<dochome>/find/#doc/Full.Name`, a page of
the doc-gen4 documentation, which this project does not build. This script writes, into
`SITE_DIR/docs/find/`,

* `decls.json`: for every declaration of the library its file and line (read from the sources
  as text: `namespace` / `end` are followed and the declaration keywords at the beginning of a
  line are read; no Lean is run), and
* `index.html`: a page that reads the name after `#doc/` and goes to that line of the source
  at BLOB_URL (for instance https://github.com/OWNER/REPO/blob/main), or, for a name that is
  not in the index, shows a link to a search of the repository.

Standard library only.
"""
import json
import os
import re
import sys

DECL = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)*'
    r'(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*'
    r'(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque)\s+'
    r'([^\s:(\[{]+)')
NS = re.compile(r'^\s*namespace\s+(\S+)')
SEC = re.compile(r'^\s*(?:noncomputable\s+)?(?:section|mutual)\b\s*(\S*)')
END = re.compile(r'^\s*end\b\s*(\S*)')


def strip_comments(text):
    """Remove block comments (nested) and line comments, keeping the line structure."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith('/-', i):
            depth += 1
            i += 2
            continue
        if depth and text.startswith('-/', i):
            depth -= 1
            i += 2
            continue
        c = text[i]
        if depth:
            if c == '\n':
                out.append(c)
            i += 1
            continue
        if text.startswith('--', i):
            while i < n and text[i] != '\n':
                i += 1
            continue
        out.append(c)
        i += 1
    return ''.join(out)


def index(root, lib):
    decls = {}
    for d, _, files in sorted(os.walk(os.path.join(root, lib))):
        for f in sorted(files):
            if not f.endswith('.lean'):
                continue
            path = os.path.join(d, f)
            rel = os.path.relpath(path, root).replace(os.sep, '/')
            with open(path, encoding='utf-8') as fh:
                lines = strip_comments(fh.read()).split('\n')
            stack = []
            for ln, line in enumerate(lines, 1):
                m = NS.match(line)
                if m:
                    stack.append(('ns', m.group(1)))
                    continue
                m = SEC.match(line)
                if m:
                    stack.append(('sec', m.group(1)))
                    continue
                m = END.match(line)
                if m and not line.strip().startswith('end)'):
                    if stack:
                        stack.pop()
                    continue
                m = DECL.match(line)
                if not m:
                    continue
                name = m.group(2)
                if m.group(1) == 'instance' and name in (':', ''):
                    continue
                ns = '.'.join(n for k, n in stack if k == 'ns')
                if name.startswith('_root_.'):
                    full = name[len('_root_.'):]
                else:
                    full = (ns + '.' if ns else '') + name
                decls.setdefault(full, [rel, ln])
    return decls


PAGE = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Lean declaration</title>
<style>
  body { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif;
         max-width: 40rem; margin: 3rem auto; padding: 0 1rem; line-height: 1.5; }
  code { font-family: ui-monospace, Menlo, Consolas, monospace; }
</style>
</head>
<body>
<p id="msg">Looking up the declaration&hellip;</p>
<noscript><p>This page needs JavaScript: it sends a link of the blueprint to the line of the
Lean source that declares the name.</p></noscript>
<script>
(function () {
  var msg = document.getElementById('msg');
  var h = decodeURIComponent(location.hash || '');
  var m = /^#doc\\/(.+)$/.exec(h);
  var name = m ? m[1] : (new URLSearchParams(location.search).get('pattern') || '');
  function show(html) { msg.innerHTML = html; }
  function esc(s) { return s.replace(/[&<>"]/g, function (c) {
    return {'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]; }); }
  if (!name) { show('No declaration name was given.'); return; }
  fetch('decls.json').then(function (r) { return r.json(); }).then(function (d) {
    var e = d.decls[name];
    if (e) { location.replace(d.base + '/' + e[0] + '#L' + e[1]); return; }
    var last = name.split('.').pop();
    show('The declaration <code>' + esc(name) + '</code> is not in the index. ' +
      '<a href="' + d.search + encodeURIComponent(last) + '">Search the repository for <code>' +
      esc(last) + '</code></a>.');
  }).catch(function () { show('The index of declarations could not be loaded.'); });
})();
</script>
</body>
</html>
"""


def main(argv):
    if len(argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    site, base = argv[1], argv[2].rstrip('/')
    root = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
    lib = None
    with open(os.path.join(root, 'lakefile.toml'), encoding='utf-8') as fh:
        in_lib = False
        for line in fh:
            if line.strip() == '[[lean_lib]]':
                in_lib = True
            elif in_lib and line.strip().startswith('name'):
                lib = line.split('=', 1)[1].strip().strip('"')
                break
    if not lib or not os.path.isdir(os.path.join(root, lib)):
        print('make_decl_index: the library directory was not found', file=sys.stderr)
        return 1
    decls = index(root, lib)
    # https://github.com/OWNER/REPO/blob/BRANCH[/SUBDIR] -> search of the repository
    m = re.match(r'^(https://github\.com/[^/]+/[^/]+)/blob/[^/]+(?:/(.*))?$', base)
    if m:
        search = m.group(1) + '/search?type=code&q=' + ('path%3A' + m.group(2) + '+' if m.group(2) else '')
    else:
        search = base + '?q='
    out = os.path.join(site, 'docs', 'find')
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, 'decls.json'), 'w', encoding='utf-8') as fh:
        json.dump({'base': base, 'search': search, 'decls': decls}, fh, ensure_ascii=False,
                  separators=(',', ':'))
    with open(os.path.join(out, 'index.html'), 'w', encoding='utf-8') as fh:
        fh.write(PAGE)
    print('make_decl_index: %d declarations -> %s' % (len(decls), os.path.relpath(out, root)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
