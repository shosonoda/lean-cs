#!/usr/bin/env bash
# Build the Lean project, extract the blueprint with LeanArchitect and render it locally.
#
# Usage:
#   ./script/generate.sh [options]
#
# Options:
#   --no-pdf         Skip the PDF version (leanblueprint pdf).
#   --no-cache       Skip `lake exe cache get`.
#   --serve [port]   Serve the generated site locally after building (default port 8000).
#   -h, --help       Show this help.
#
# Output:
#   .lake/build/blueprint/   TeX extracted from the @[blueprint] annotations
#   blueprint/web/           web version of the blueprint
#   blueprint/print/         PDF version of the blueprint
#   site/                    home page + blueprint, ready for ./script/publish-page.sh

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=lib.sh
source "$SCRIPT_DIR/lib.sh"
cd "$ROOT_DIR"

WITH_PDF=1 WITH_CACHE=1 SERVE=0 PORT=8000
while [ $# -gt 0 ]; do
  case "$1" in
    --no-pdf)   WITH_PDF=0; shift ;;
    --no-cache) WITH_CACHE=0; shift ;;
    --serve)    SERVE=1; shift; if [ $# -gt 0 ] && [[ "$1" =~ ^[0-9]+$ ]]; then PORT="$1"; shift; fi ;;
    -h|--help)  usage; exit 0 ;;
    *)          die "unknown option: $1 (see --help)" ;;
  esac
done

require_cmd lake "Install elan: https://github.com/leanprover/elan"
require_cmd leanblueprint "Install it with: pip install leanblueprint"

LIB="$(project_lib_name)"
[ -n "$LIB" ] || die "could not read the library name from lakefile.toml"
has_dependency LeanArchitect || die "LeanArchitect is not in lake-manifest.json; run 'lake update' first"

if [ "$WITH_CACHE" = 1 ] && has_dependency mathlib; then
  info "Fetching the Mathlib cache"
  lake exe cache get
fi

info "Building the Lean project"
lake build

info "Extracting the blueprint (lake build :blueprint)"
lake build :blueprint
LIB_TEX=".lake/build/blueprint/library/$LIB.tex"
[ -f "$LIB_TEX" ] || die "expected $LIB_TEX to be generated; is '$LIB' the library name in lakefile.toml?"

info "Rendering the web version (leanblueprint web)"
# plasTeX only logs an error when it cannot load the `blueprint` package (for instance when
# pygraphviz is linked against a Graphviz library that has since been upgraded) and goes on to
# render pages without status marks, Lean links and dependency graphs. The package writes
# blueprint/lean_decls, so its absence after the run means that the package was not loaded.
rm -f blueprint/lean_decls
rm -rf blueprint/web   # generated output: pages of an earlier build would otherwise survive (chapter files are numbered)
leanblueprint web
[ -s blueprint/lean_decls ] || die "plasTeX did not load the 'blueprint' package (see 'ERROR: Loading package' above);
  the web version is incomplete. If pygraphviz is the cause (python3 -c 'import pygraphviz' fails), reinstall it;
  the 2.x wheels carry their own Graphviz libraries and do not depend on the installed Graphviz:
    pip install --upgrade --force-reinstall pygraphviz"

if [ "$WITH_PDF" = 1 ]; then
  if command -v latexmk >/dev/null 2>&1; then
    info "Rendering the PDF version (leanblueprint pdf)"
    # The blueprint has several thousand labelled statements: the default string pool of TeX
    # (pool_size, about 6 MB) overflows ("TeX capacity exceeded, sorry [pool size=...]").
    # These kpathsea variables are read at run time; values given in the environment win.
    pool_size="${pool_size:-40000000}" max_strings="${max_strings:-2000000}" leanblueprint pdf
  else
    warn "latexmk not found; skipping the PDF (install TeX Live or pass --no-pdf to silence this)"
    WITH_PDF=0
  fi
fi

if has_dependency checkdecls && [ -f blueprint/lean_decls ]; then
  info "Checking that every declaration in the blueprint exists (checkdecls)"
  lake exe checkdecls blueprint/lean_decls
fi

info "Assembling site/"
SITE="$ROOT_DIR/site"
rm -rf "$SITE"
mkdir -p "$SITE"
cp -R "$ROOT_DIR/home_page/." "$SITE/"
cp -R "$ROOT_DIR/blueprint/web" "$SITE/blueprint"
if [ "$WITH_PDF" = 1 ] && [ -f blueprint/print/print.pdf ]; then
  cp blueprint/print/print.pdf "$SITE/blueprint.pdf"
fi
touch "$SITE/.nojekyll"

# The home pages link into the blueprint with placeholders href="bp:LABEL"; rewrite them to
# blueprint/<file>.html#LABEL in the assembled site.
if [ -f script/resolve_blueprint_links.py ]; then
  info "Resolving the blueprint links of the home pages (resolve_blueprint_links.py)"
  python3 script/resolve_blueprint_links.py "$SITE"
fi

# The home pages refer to the paper by label, with placeholders href="paper:LABEL" and
# <span data-paper-version></span>; fill in the numbers of the current version of the paper from
# the data file and write the page paper.html (statements, sections, declarations). An unknown
# label stops the script.
if [ -f script/render_paper_refs.py ] && [ -f home_page/paper-map.json ]; then
  info "Filling in the references to the paper and writing paper.html (render_paper_refs.py)"
  python3 script/render_paper_refs.py "$SITE" home_page/paper-map.json
fi

# With a public repository configured (publish.env): the link "Source code" of the home page
# and an index that sends the "Lean" links of the blueprint to the lines of the sources.
load_config
if [ -n "${PUBLIC_REPO:-}" ]; then
  PUBLIC_REPO="$(normalize_repo "$PUBLIC_REPO")"
  CODE_URL="$(public_code_url)"
  for f in "$SITE"/*.html; do
    [ -f "$f" ] || continue
    CODE_URL="$CODE_URL" perl -0pi -e 's{https://github\.com/OWNER/REPO}{$ENV{CODE_URL}}g' "$f"
  done
  info "Indexing the declarations for the Lean links of the blueprint (make_decl_index.py)"
  python3 script/make_decl_index.py "$SITE" "$(public_blob_url)"
fi

ok "Blueprint generated in site/ (open site/index.html, or use --serve)"

if [ "$SERVE" = 1 ]; then
  require_cmd python3
  info "Serving http://localhost:$PORT/ (Ctrl-C to stop)"
  python3 -m http.server "$PORT" --directory "$SITE"
fi
