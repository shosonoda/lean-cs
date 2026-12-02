#!/usr/bin/env bash
# Compile one Lean file with the options that `lake build` applies (lakefile.toml, leanOptions).
# Usage: ./script/leancheck.sh path/to/File.lean
set -euo pipefail
cd "$(dirname "$0")/.."
exec lake env lean -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
  -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false "$@"
