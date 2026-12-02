#!/bin/bash
# leanmod.sh FILE.lean -- compile one module of the library and, if it has no error, install
# its object file where `lake env lean` finds it, without `lake build`.
#
# For parallel work on files that import each other: an agent refreshes the object file of its
# own module only, and never rebuilds (or removes, even for a moment) a module of someone else.
# Downstream files then compile against the latest version of this module that compiled.
# Lake does not know these object files (no trace): a later `lake build` builds the module again.
#
#   ./script/leanmod.sh TC0SubExp/Uniform/Arith/AddLaws.lean
#
# Output: the messages of Lean (errors, warnings, `sorry` warnings). Exit code 0 and the line
# `leanmod: installed MODULE` when the object file was written; 1 and no change otherwise.
set -euo pipefail
cd "$(dirname "$0")/.."
f=${1:?usage: leanmod.sh FILE.lean}
case "$f" in
  TC0SubExp/*.lean) ;;
  *) echo "leanmod: FILE must be a path TC0SubExp/....lean relative to the project root" >&2; exit 2 ;;
esac
[ -f "$f" ] || { echo "leanmod: no such file: $f" >&2; exit 2; }
out=".lake/build/lib/lean/${f%.lean}.olean"
mkdir -p "$(dirname "$out")"
tmp="$out.tmp.$$"
trap 'rm -f "$tmp"' EXIT
if lake env lean -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
  -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false -o "$tmp" "$f"; then
  if [ -s "$tmp" ]; then
    mv "$tmp" "$out"
    mod=${f%.lean}
    echo "leanmod: installed ${mod//\//.}"
    exit 0
  fi
fi
echo "leanmod: NOT installed (errors above); the previous object file, if any, is unchanged" >&2
exit 1
