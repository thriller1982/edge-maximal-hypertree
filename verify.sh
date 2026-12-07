#!/usr/bin/env bash
# Clean, independent verification of current formal declarations and Python tests.
# Rebuilds both asymptotic directions and checks the selected theorem axioms.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lean_bin=${LEAN_BIN:-lean}
VERSION=$("$lean_bin" --version)
printf '%s\n' "$VERSION"
[[ $VERSION == "Lean (version 4.35.0-rc2,"* ]]
work=$(mktemp -d "$PWD/.clean.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work"
export PYTHONDONTWRITEBYTECODE=1
modules=(StatementModel Model Reversal Locality Locate Wedge Budget WeightedBudget Nonisolated GraphCount ShadowCount WedgeGraph Components ComponentSize PairSets LocalAccount GlobalAccount Main ModelAudit LinearGraph LinearBudget LinearLocal ExactGraph LinearMain Audit $(cat .upper-modules))
python3 - "${modules[@]}" <<'PY_SCAN'
from pathlib import Path
import re, sys
modules=set(sys.argv[1:])
for name in modules:
    path=Path('Lean',name+'.lean')
    s=path.read_text()
    s=re.sub(r'/\*.*?\*/','',s,flags=re.S)
    s=re.sub(r'/-.*?-/','',s,flags=re.S)
    s=re.sub(r'(?m)--[^\n]*','',s)
    hit=re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial)\b',s)
    assert not hit, (path, hit.group(1))
    uses=set(re.findall(r'(?m)^(?:public )?import ([A-Za-z0-9_.]+)',s))
    assert uses <= modules|{'Init'}, (path,uses-modules-{'Init'})
print(f'Checked {len(modules)} Lean sources for allowed imports and declarations')
PY_SCAN
for module in "${modules[@]}"; do
  python3 tests/timed.py "$module" \
    "$lean_bin" -j1 -M768 --trust=0 -o "$work/$module.olean" "--root=$PWD/Lean" "$PWD/Lean/$module.lean" 2>&1 |
    tee "$work/$module.txt"
done
python3 - "$work/Audit.txt" "$work/UpperAudit.txt" <<'PY'
import re, sys
p = "".join(open(arg).read() for arg in sys.argv[1:])
entries = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$", p, re.M)
assert len(entries)==131, (len(entries), p)
for name, axioms in entries:
    bad = {x.strip() for x in axioms.split(',') if x} - {'propext', 'Classical.choice', 'Quot.sound'}
    assert not bad, (name, bad)
print(f"Verified {len(entries)} axiom entries")
PY
python3 tests/wedge_budget.py
python3 tests/threshold_weights.py
python3 tests/linear_error.py

python3 tests/portal_nowrap.py
python3 tests/completion_audit.py
python3 tests/role_certificate.py
python3 tests/sphere_audit.py
python3 tests/stability_audit.py
python3 tests/clipped_weights.py
python3 tests/diagonal_audit.py
