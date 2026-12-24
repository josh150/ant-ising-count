#!/bin/sh
# Build the proofs, then check axioms, sources, the kernel and the definitions. The build comes first;
# the checks after it run side by side.
set -eu
cd "$(dirname "$0")"
lake build Challenge Solution Examples
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake env lean Solution.lean > "$work/axioms.txt" 2>&1 & p1=$!
lake env lean scripts/Trace.lean > "$work/lean.txt" 2>&1 & p2=$!
python3 scripts/model.py > "$work/model.txt" 2>&1 & p3=$!
python3 scripts/sampling.py > "$work/sampling.txt" 2>&1 & p4=$!
lake env leanchecker Model Count Torus Connect Chain Criterion Follow Solution > "$work/kernel1.txt" 2>&1 & p5=$!
lake env leanchecker Examples > "$work/kernel2.txt" 2>&1 & p6=$!
fail=0
wait $p1 || { cat "$work/axioms.txt"; fail=1; }
wait $p2 || { cat "$work/lean.txt"; fail=1; }
wait $p3 || { cat "$work/model.txt"; fail=1; }
wait $p4 || { cat "$work/sampling.txt"; fail=1; }
wait $p5 || { cat "$work/kernel1.txt"; fail=1; }
wait $p6 || { cat "$work/kernel2.txt"; fail=1; }
[ $fail = 0 ] || exit 1
cat "$work/axioms.txt"
echo "leanchecker replayed all 9 modules"
python3 - "$work" <<'P'
import json, re, sys
from pathlib import Path
work = Path(sys.argv[1]); read = lambda f: (work / f).read_text()
text = read('axioms.txt')
expected = set(json.loads(Path('comparator.json').read_text())['theorem_names'])
reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
assert {name for name, _ in reports} == expected and len(reports) == len(expected)
for name, axioms in reports:
    assert {a.strip() for a in axioms.split(',') if a.strip()} <= {'propext', 'Classical.choice', 'Quot.sound'}, name
files = sorted(p for p in Path('.').glob('*.lean') if p.name != 'Challenge.lean')
for path in files:
    code = re.sub(r'/-.*?-/|--[^\n]*', '', path.read_text(), flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b', code), path
assert len(files) == 9
print(f'All {len(expected)} axiom reports and {len(files)} proof sources passed')
data = lambda t: [l.strip() for l in t.splitlines() if l.startswith('DATA')]
lean = data(read('lean.txt')); python = data(read('model.txt')) + data(read('sampling.txt'))
assert len(lean) == 11 and lean == python, 'the Lean definitions and the Python models differ'
print('Lean and Python agree on five runs (1801 states) and six full counts of states')
print(*[l for f in ('model.txt', 'sampling.txt') for l in read(f).splitlines() if not l.startswith('DATA')], sep='\n')
P
