#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
if [[ -e .lake/packages ]]; then
    export PUBLIC_GOODS_PACKAGES="$(realpath -e .lake/packages)"
else
    export PUBLIC_GOODS_PACKAGES="$(realpath -e "${PUBLIC_GOODS_PACKAGES:-../mathlib-cache}")"
fi
temp=$(mktemp -d .lake/rebuild.XXXXXXXX)
trap 'rm -rf -- "$temp"' EXIT
sha256sum --check SHA256SUMS.txt
cp .gitignore PublicGoods.lean README.md assumptions.tsv audit.py build.sh clean-check.sh \
    lake-manifest.json lakefile.toml lean-toolchain main.tex verify.py "$temp/"
(cd "$temp" && ./build.sh)
for file in Audit.lean main.pdf axioms.txt verification.txt SHA256SUMS.txt; do
    cmp "$file" "$temp/$file"
    printf 'IDENTICAL %s\n' "$file"
done
echo 'PASS clean rebuild'
