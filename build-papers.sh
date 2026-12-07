#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
mkdir -p .paper-build
export XDG_CACHE_HOME=$PWD/.paper-build/cache
export XDG_CONFIG_HOME=$PWD/.paper-build/config
for lang in en zh; do
  tectonic -X compile "paper/paper-$lang.tex" --outdir .paper-build --keep-logs
  if grep -Eq 'Overfull|Missing character|undefined references' ".paper-build/paper-$lang.log"; then
    printf '%s\n' "Unexpected TeX warning for $lang" >&2
    exit 1
  fi
  pdftoppm -r 112 -png ".paper-build/paper-$lang.pdf" ".paper-build/$lang-page"
done
