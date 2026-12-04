#!/usr/bin/env python3
"""Fill in the references to the paper in the home pages and write the page `paper.html`.

Usage:
    python3 script/render_paper_refs.py SITE_DIR MAP.json
    python3 script/render_paper_refs.py --check MAP.json FILE.html...

The numbers of sections and statements of the paper change from version to version of the
manuscript; its labels and the names of the Lean declarations do not.  The home pages therefore
refer to the paper by label, with placeholders, and the numbers are filled in when the site is
assembled, from the data file MAP.json (`home_page/paper-map.json`):

    <a href="paper:LABEL"></a>                       ->  <a href="paper.html#LABEL" title="...">kind and number</a>
    <a href="paper:LABEL" data-form="number"></a>    ->  the number alone
    <a href="paper:LABEL">some text</a>              ->  only href and title are rewritten
    <span data-paper-version></span>                 ->  the date of the version of the paper

SITE_DIR is the assembled site: the top-level `*.html` files are rewritten in place (everything
outside the placeholders stays byte-identical) and `SITE_DIR/paper.html` is written: the table of
the statements with the declarations of the library that each one names, the table of sections,
and the table of declarations (each declaration is linked to its line in the sources through
`docs/find/`).  An unknown label or a malformed placeholder is an error: the file, the line and
the label are printed, nothing is written, the exit status is 1.  With --check only the
placeholders of the given files are verified.  Standard library only.
"""
import html
import json
import re
import sys
from pathlib import Path
from urllib.parse import quote

A_TAG_RE = re.compile(r'<a\b[^>]*>', re.IGNORECASE | re.DOTALL)
HREF_RE = re.compile(r'''\bhref\s*=\s*(?:"([^"]*)"|'([^']*)')''', re.IGNORECASE)
FORM_RE = re.compile(r'''\s*\bdata-form\s*=\s*(?:"([^"]*)"|'([^']*)')''', re.IGNORECASE)
TITLE_RE = re.compile(r'''\btitle\s*=''', re.IGNORECASE)
PAPER_HREF_ANY = re.compile(r'''\bhref\s*=\s*["']?paper:''', re.IGNORECASE)
VERSION_RE = re.compile(r'<span\s+data-paper-version\s*>\s*</span>', re.IGNORECASE)
GREEK = {'alpha': '\u03b1', 'beta': '\u03b2', 'gamma': '\u03b3', 'delta': '\u03b4',
         'epsilon': '\u03b5', 'varepsilon': '\u03b5', 'lambda': '\u03bb', 'mu': '\u03bc',
         'pi': '\u03c0', 'sigma': '\u03c3', 'tau': '\u03c4', 'Delta': '\u0394'}
SUPERSCRIPT = {'0': '\u2070', '1': '\u00b9', '2': '\u00b2', '3': '\u00b3'}


# ---------------------------------------------------------------------------------------------
# The data file
# ---------------------------------------------------------------------------------------------

class PaperMap:
    def __init__(self, path):
        with open(path, encoding='utf-8') as fh:
            d = json.load(fh)
        self.title = d['title']
        self.version = d['version']
        self.ns = d.get('namespace', 'TC0SubExp')
        self.statements = d['statements']
        self.sections = d['sections']
        self.decls = d['decls']
        self.full_names = d.get('full_names', {})
        self.info = {}
        for s in self.statements:
            self.info[s['label']] = {'kind': s['kind'], 'number': s['number'],
                                     'name': s.get('name'), 'is_statement': True}
        for s in self.sections:
            num = s['number']
            kind = 'Appendix' if num[:1].isalpha() else 'Section'
            self.info[s['label']] = {'kind': kind, 'number': num, 'name': s.get('title'),
                                     'is_statement': False, 'level': s['level']}

    def display(self, label):
        i = self.info[label]
        return '%s %s' % (i['kind'], i['number'])


def balanced(s, i):
    """s[i] == '{': (content, index after the closing brace) or None."""
    depth = 0
    for j in range(i, len(s)):
        if s[j] == '\\':
            continue
        if s[j] == '{':
            depth += 1
        elif s[j] == '}':
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
    return None


def texorpdfstring(s, which):
    """Replace \\texorpdfstring{A}{B} by A (which = 0) or by B (which = 1)."""
    while True:
        m = re.search(r'\\texorpdfstring\s*\{', s)
        if not m:
            return s
        a = balanced(s, m.end() - 1)
        j = a[1] if a else None
        while j is not None and j < len(s) and s[j] == ' ':
            j += 1
        b = balanced(s, j) if a and j < len(s) and s[j] == '{' else None
        if not (a and b):
            s = s[:m.start()] + s[m.end():]
            continue
        s = s[:m.start()] + (a[0], b[0])[which] + s[b[1]:]


def resolve_refs(s, pm):
    """\\ref{label} -> the number of the label (text of the label if unknown)."""
    def rep(m):
        lab = m.group(1).strip()
        return pm.info[lab]['number'] if lab in pm.info else lab
    return re.sub(r'\\ref\s*\{([^{}]*)\}', rep, s)


def tex_html(s, pm):
    """HTML text of a name or title: the TeX math stays in $...$ for MathJax."""
    s = texorpdfstring(s, 0)
    s = resolve_refs(s, pm).replace('~', ' ')
    return html.escape(s, quote=False)


def tex_plain(s, pm):
    """Plain text of a name or title (for title attributes)."""
    s = texorpdfstring(s, 1)
    s = resolve_refs(s, pm).replace('~', ' ')
    s = re.sub(r'\\mathsf\s*\{([^{}]*)\}', r'\1', s)
    s = re.sub(r'\^\s*\{?0\}?', '\u2070', s)
    s = re.sub(r'\^\{([^{}]*)\}', lambda m: '^' + (m.group(1) if len(m.group(1)) == 1
                                                 else '(' + m.group(1) + ')'), s)
    s = re.sub(r'\\([A-Za-z]+)', lambda m: GREEK.get(m.group(1), m.group(1)), s)
    s = re.sub(r'[{}$]', '', s).replace('\\', '')
    return re.sub(r'\s+', ' ', s).strip()


def title_attr(pm, label):
    name = pm.info[label]['name']
    tail = 'in the version of the paper of %s' % pm.version
    text = '%s, %s' % (tex_plain(name, pm), tail) if name else tail
    return html.escape(text, quote=True)


# ---------------------------------------------------------------------------------------------
# Placeholders
# ---------------------------------------------------------------------------------------------

def find_placeholders(text, pm, fname):
    """Return (replacements, errors, labels).  A replacement is (start, end, new_text)."""
    reps, errs, labels = [], [], set()

    def err(pos, msg):
        errs.append('%s:%d: %s' % (fname, text.count('\n', 0, pos) + 1, msg))
    n_href = len(PAPER_HREF_ANY.findall(text))
    done = 0
    for m in A_TAG_RE.finditer(text):
        tag = m.group(0)
        if not PAPER_HREF_ANY.search(tag):
            continue
        done += 1
        h = HREF_RE.search(tag)
        raw = (h.group(1) if h.group(1) is not None else h.group(2)) if h else None
        if raw is None or not raw.startswith('paper:'):
            err(m.start(), 'malformed placeholder %s' % tag)
            continue
        label = html.unescape(raw[len('paper:'):]).strip()
        close = text.find('</a>', m.end())
        inner_end = close
        if close < 0 or re.search(r'<a\b', text[m.end():close], re.IGNORECASE):
            err(m.start(), 'placeholder paper:%s has no closing </a>' % label)
            continue
        inner = text[m.end():inner_end]
        f = FORM_RE.search(tag)
        form = None
        if f:
            form = f.group(1) if f.group(1) is not None else f.group(2)
            if form != 'number':
                err(m.start(), 'unknown data-form "%s" in paper:%s' % (form, label))
                continue
        if label not in pm.info:
            err(m.start(), 'unknown label "%s"' % label)
            continue
        labels.add(label)
        empty = inner.strip() == ''
        if form and not empty:
            err(m.start(), 'data-form="number" with a text in paper:%s' % label)
            continue
        new_tag = tag
        new_tag = FORM_RE.sub('', new_tag, count=1) if f else new_tag
        h2 = HREF_RE.search(new_tag)
        href = 'href="paper.html#%s"' % quote(label, safe=':-._~')
        new_tag = new_tag[:h2.start()] + href + new_tag[h2.end():]
        if not TITLE_RE.search(new_tag):
            new_tag = new_tag[:-1] + ' title="%s">' % title_attr(pm, label)
        if empty:
            content = pm.info[label]['number'] if form else pm.display(label)
            reps.append((m.start(), close + 4, '%s%s</a>' % (new_tag, html.escape(content))))
        else:
            reps.append((m.start(), m.end(), new_tag))
    if done != n_href:
        err(0, 'malformed placeholder: %d href="paper:..." occurrences, %d well-formed tags'
            % (n_href, done))
    for v in VERSION_RE.finditer(text):
        reps.append((v.start(), v.end(), '<span>%s</span>' % html.escape(pm.version)))
    stripped = VERSION_RE.sub('', text)
    k = stripped.find('data-paper-version')
    if k >= 0:
        err(text.find('data-paper-version'), 'malformed data-paper-version placeholder')
    return reps, errs, labels


def apply(text, reps):
    out, pos = [], 0
    for a, b, new in sorted(reps):
        out.append(text[pos:a])
        out.append(new)
        pos = b
    out.append(text[pos:])
    return ''.join(out)


# ---------------------------------------------------------------------------------------------
# paper.html
# ---------------------------------------------------------------------------------------------

CSS = """
    :root { color-scheme: light dark; --fg: #1a1a1a; --bg: #ffffff; --muted: #666; --card: #f5f5f7; --accent: #2a6fdb; }
    @media (prefers-color-scheme: dark) { :root { --fg: #eee; --bg: #121212; --muted: #aaa; --card: #1e1e22; --accent: #7fb0ff; } }
    body { margin: 0; padding: 0 16px; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif; color: var(--fg); background: var(--bg); line-height: 1.5; }
    main { max-width: 1000px; margin: 0 auto; padding: 48px 0 64px; }
    h1 { margin: 0 0 4px; font-size: 2rem; }
    h2 { margin: 36px 0 12px; font-size: 1.3rem; }
    #subtitle { margin: 0 0 32px; color: var(--muted); }
    a { color: var(--accent); }
    p.nav a { font-weight: 600; text-decoration: none; }
    code { font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 0.92em; }
    table { border-collapse: collapse; width: 100%; font-size: 0.9rem; }
    th, td { text-align: left; padding: 6px 10px; border-bottom: 1px solid var(--card); vertical-align: top; }
    th { background: var(--card); }
    td.num { white-space: nowrap; }
    tr:target td { background: var(--card); }
    .scroll { overflow-x: auto; }
    footer { margin-top: 40px; color: var(--muted); font-size: 0.85rem; }
"""

MATHJAX = """<script>
window.MathJax = {
  tex: { inlineMath: [['$', '$'], ['\\\\(', '\\\\)']], macros: { PTK: '\\\\mathsf{PTK}' } },
  svg: { fontCache: 'global' },
  options: { skipHtmlTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code'] }
};
</script>
<script defer src="https://cdn.jsdelivr.net/npm/mathjax@3.2.2/es5/tex-svg.js"></script>
"""


def decl_link(pm, name):
    full = pm.full_names.get(name) or '%s.%s' % (pm.ns, name)
    href = 'docs/find/#doc/%s' % quote(full, safe=".'_-!?")
    return '<a href="%s"><code>%s</code></a>' % (href, html.escape(name))


def anchor(label):
    return quote(label, safe=':-._~')


def render_paper_page(pm, referenced):
    is_row_section = set()
    for s in pm.sections:
        top = '.' not in s['number']
        if top or s['label'] in referenced:
            is_row_section.add(s['label'])
    # subsections cited by the table of declarations get a row too
    cited = set()
    for lst in pm.decls.values():
        cited.update(lst)
    for s in pm.sections:
        if s['label'] in cited:
            is_row_section.add(s['label'])
    appendix_ref = 'in an appendix'
    if 'app:names' in pm.info:
        is_row_section.add('app:names')
        appendix_ref = 'in an appendix (<a href="#app:names">%s</a>)' % html.escape(pm.display('app:names'))
    other_ns = ''
    if pm.full_names:
        other_ns = ' %d declarations of other namespaces of the library are written with their full names.' % len(pm.full_names)
    out = []
    w = out.append
    w('<!DOCTYPE html>\n<html lang="en">\n<head>\n  <meta charset="utf-8">\n'
      '  <meta name="viewport" content="width=device-width, initial-scale=1">\n'
      '  <title>Statements of the paper and declarations of the library</title>\n'
      '  <style>%s  </style>\n%s</head>\n<body>\n  <main>\n' % (CSS, MATHJAX))
    w('    <h1>Statements of the paper and declarations of the library</h1>\n')
    w('    <p id="subtitle">%s</p>\n' % html.escape(pm.title))
    w('    <p class="nav"><a href="index.html">&larr; Project page</a> &middot; '
      '<a href="comparator.html">Comparator certificate</a> &middot; <a href="blueprint/">Blueprint</a></p>\n')
    w('    <p>This table lists the numbered statements of the paper '
      '(<a href="https://arxiv.org/abs/2612.06123">arXiv:2612.06123</a>) by label and the declarations of '
      'the Lean library that each one names. The numbers are those of the version of the paper of '
      '%s. They change from one version of the paper to the next; the labels and the names of the '
      'declarations do not, and the other pages of this site refer to the paper by label. '
      'Theorem A and Theorem B are the main theorems. A declaration is written relative to the '
      'namespace <code>%s</code>.%s Each declaration is linked to its line in the sources. The paper lists the same '
      'correspondence by statement %s; it has further statements, proved in the '
      'text only, that are not in this table.</p>\n'
      % (html.escape(pm.version), html.escape(pm.ns), other_ns, appendix_ref))
    w('    <h2 id="statements">Statements</h2>\n    <div class="scroll">\n    <table>\n'
      '      <thead><tr><th>Number</th><th>Kind</th><th>Label</th><th>Name</th>'
      '<th>Declarations (<code>%s.</code>)</th></tr></thead>\n      <tbody>\n' % html.escape(pm.ns))
    for s in pm.statements:
        decls = ', '.join(decl_link(pm, d) for d in s['decls'])
        w('      <tr id="%s"><td class="num">%s</td><td>%s</td><td><code>%s</code></td><td>%s</td>'
          '<td>%s</td></tr>\n'
          % (html.escape(anchor(s['label'])), html.escape(s['number']), html.escape(s['kind']),
             html.escape(s['label']), tex_html(s['name'], pm) if s.get('name') else '', decls))
    w('      </tbody>\n    </table>\n    </div>\n')
    w('    <h2 id="sections">Sections</h2>\n    <div class="scroll">\n    <table>\n'
      '      <thead><tr><th>Number</th><th>Label</th><th>Title</th></tr></thead>\n      <tbody>\n')
    for s in pm.sections:
        if s['label'] not in is_row_section:
            continue
        w('      <tr id="%s"><td class="num">%s</td><td><code>%s</code></td><td>%s</td></tr>\n'
          % (html.escape(anchor(s['label'])), html.escape(pm.display(s['label'])),
             html.escape(s['label']), tex_html(s['title'], pm)))
    w('      </tbody>\n    </table>\n    </div>\n')
    w('    <h2 id="declarations">Declarations</h2>\n    <p>For each declaration, the statements that '
      'name it, then the sections whose text cites it.</p>\n    <div class="scroll">\n    <table>\n'
      '      <thead><tr><th>Declaration</th><th>Statements and sections</th></tr></thead>\n'
      '      <tbody>\n')
    for name, labs in pm.decls.items():
        items = []
        for lab in labs:
            if lab not in pm.info or (not pm.info[lab]['is_statement']
                                      and lab not in is_row_section):
                continue
            items.append('<a href="#%s">%s</a> (<code>%s</code>)'
                         % (html.escape(anchor(lab)), html.escape(pm.display(lab)), html.escape(lab)))
        w('      <tr><td>%s</td><td>%s</td></tr>\n' % (decl_link(pm, name), '; '.join(items)))
    w('      </tbody>\n    </table>\n    </div>\n')
    w('    <footer>Numbers as of the version of the paper of %s. Generated when the site is '
      'assembled.</footer>\n  </main>\n</body>\n</html>\n' % html.escape(pm.version))
    return ''.join(out)


# ---------------------------------------------------------------------------------------------

def main(argv):
    if not argv or argv[0] in ('-h', '--help'):
        print(__doc__.strip(), file=sys.stderr)
        return 2
    check = argv[0] == '--check'
    if check:
        if len(argv) < 3:
            print(__doc__.strip(), file=sys.stderr)
            return 2
        map_path, pages = argv[1], [Path(p) for p in argv[2:]]
        site = None
    else:
        if len(argv) != 2:
            print(__doc__.strip(), file=sys.stderr)
            return 2
        site, map_path = Path(argv[0]), argv[1]
        if not site.is_dir():
            print('render_paper_refs: %s is not a directory' % site, file=sys.stderr)
            return 2
        pages = sorted(p for p in site.glob('*.html') if p.name != 'paper.html')
    pm = PaperMap(map_path)
    errors, plan, all_labels, n_ph = [], [], set(), 0
    for p in pages:
        text = p.read_text(encoding='utf-8')
        reps, errs, labels = find_placeholders(text, pm, str(p))
        errors += errs
        all_labels |= labels
        n_ph += len(reps)
        if reps:
            plan.append((p, text, reps))
    if errors:
        for e in errors:
            print('render_paper_refs: ' + e, file=sys.stderr)
        return 1
    if not check:
        for p, text, reps in plan:
            p.write_text(apply(text, reps), encoding='utf-8')
        (site / 'paper.html').write_text(render_paper_page(pm, all_labels), encoding='utf-8')
    print('render_paper_refs: %d placeholders in %d files, %d labels%s'
          % (n_ph, len(plan), len(all_labels), '' if check else '; paper.html written'))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
