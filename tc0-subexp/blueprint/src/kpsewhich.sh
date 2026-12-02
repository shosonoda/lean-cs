#!/bin/sh
# Used by plasTeX in place of kpsewhich (see `kpsewhich=` in plastex.cfg).
#
# plasTeX starts one kpsewhich process for every \input, about 0.1 s each. LeanArchitect writes
# one file per blueprint node and inputs it by its absolute path, so a blueprint with 3,400
# nodes spent more than six minutes locating files whose location is already known. This
# wrapper answers for the files that exist at the given absolute path (with or without the
# .tex extension, as kpsewhich does) and asks kpsewhich for everything else.
case "$1" in
  /*)
    if [ -f "$1.tex" ]; then printf '%s\n' "$1.tex"; exit 0; fi
    if [ -f "$1" ]; then printf '%s\n' "$1"; exit 0; fi
    ;;
esac
exec kpsewhich "$@"
