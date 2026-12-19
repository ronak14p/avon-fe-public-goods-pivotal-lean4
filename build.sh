#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$HOME/.local/bin:$PATH"
export LEAN_NUM_THREADS=4 SOURCE_DATE_EPOCH=1704067200 TZ=UTC LC_ALL=C.UTF-8
mkdir -p .lake/build/lib/lean
if [[ ! -e .lake/packages ]]; then
    cache=$(realpath -e "${PUBLIC_GOODS_PACKAGES:-../mathlib-cache}")
    ln -s "$cache" .lake/packages
fi
[[ $(lean --version) == "Lean (version 4.33.1,"* ]]
[[ $(tectonic --version) == "Tectonic 0.17.0" ]]
python3 - <<'PY'
from pathlib import Path
import json, subprocess
for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    root = Path(".lake/packages") / package["name"]
    head = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    if head != package["rev"]:
        raise SystemExit("Wrong pinned revision for " + package["name"])
PY
python3 audit.py generate
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o .lake/build/lib/lean/PublicGoods.olean PublicGoods.lean
lake env lean -DwarningAsError=true Audit.lean > axioms.txt
python3 audit.py
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex >.lake/typeset.log 2>&1 || {
    tail -30 .lake/typeset.log >&2
    exit 1
}
mv main.log .lake/main.log
if grep -E 'Overfull|Underfull|Warning|Missing character|undefined references' .lake/main.log; then
    exit 1
fi
pages=$(pdfinfo main.pdf | awk '/^Pages:/ {print $2}')
[[ "$pages" == 12 ]]
echo "PDF pages $pages"
sha256sum .gitignore Audit.lean PublicGoods.lean README.md assumptions.tsv audit.py \
    axioms.txt build.sh clean-check.sh lake-manifest.json lakefile.toml lean-toolchain \
    main.pdf main.tex verification.txt verify.py > SHA256SUMS.txt
sha256sum --check SHA256SUMS.txt
