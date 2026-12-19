"""Generate the complete declaration list and fail closed on the audit output."""
from pathlib import Path
import csv
import re
import sys

source = Path("PublicGoods.lean").read_text()
blocked = r"\b(sorry|admit|axiom|native_decide|unsafe|opaque|implemented_by|extern)\b"
decls = re.findall(r"^(theorem|def|abbrev|structure) (\w+)", source, re.M)
names = ["PublicGoods." + s for _, s in decls]
audit = "import PublicGoods\n\n" + "".join("#print axioms " + name + "\n" for name in names)
if sys.argv[1:] == ["generate"]:
    Path("Audit.lean").write_text(audit)
if audit != Path("Audit.lean").read_text() or not names:
    raise SystemExit("Stale or empty audit")
for file in Path(".").glob("*.lean"):
    if re.search(blocked, file.read_text()):
        raise SystemExit(f"Rejected token in {file}")
if sys.argv[1:] == ["generate"]:
    sys.exit()
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
rows = Path("axioms.txt").read_text().splitlines()
if len(rows) != len(names):
    raise SystemExit("Incomplete audit")
for name, row in zip(names, rows):
    m = re.fullmatch("'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", row)
    if not m:
        raise SystemExit("Unexpected output: " + row)
    if m[1]:
        seen.update(m[1].split(", "))
if not seen <= allowed:
    raise SystemExit("Unexpected dependencies: " + str(seen - allowed))
print(sum(k == "theorem" for k, _ in decls), "theorems;", len(names), "declarations checked")
print("Dependencies:", ", ".join(sorted(seen)))


with Path("assumptions.tsv").open(newline="") as ledger:
    entries = list(csv.DictReader(ledger, delimiter="\t"))
if not entries or any(len(row) != 6 or not all(row.values()) for row in entries):
    raise SystemExit("Malformed ledger")
listed = {name for row in entries for name in row["Lean declarations"].split()}
proved = {name for kind, name in decls if kind == "theorem"}
if listed != proved:
    raise SystemExit("Ledger mismatch: " + str(sorted(listed ^ proved)))
paper = Path("main.tex").read_text()
if f"{len(proved)} named theorems" not in paper or f"all {len(names)} top-level" not in paper:
    raise SystemExit("Stale manuscript counts")
print(len(entries), "ledger rows cover every theorem")
