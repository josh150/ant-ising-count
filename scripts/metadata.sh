#!/bin/bash
# Pass a clean checkout of PalomarSubmission with its Python requirements.
set -eu
verifier=$(cd "$1" && pwd)
cd "$(dirname "$0")/.."
pin=caa497978142027688f3644be6a876fc0a797180
test "$(git -C "$verifier" rev-parse HEAD)" = "$pin"
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$verifier${PYTHONPATH:+:$PYTHONPATH}" python3 - "$pin" <<'PY'
import sys, yaml, json
from pathlib import Path
from scripts.submission_contract import load_formalization_metadata
from scripts.source_requirements import inspect_lean_sources
from scripts.verify_submission import repository_license_file
path = Path('formalization.yaml')
meta = load_formalization_metadata(path)
config = json.loads(Path('comparator.json').read_text())
workflow = yaml.load(Path('.github/workflows/palomar-preflight.yml').read_text(), Loader=yaml.BaseLoader)
job = workflow['jobs']['palomar-preflight']
assert [s['lean'] for s in meta['alignment']['statements']] == config['theorem_names']
assert all(s['module'] == config['solution_module'] for s in meta['alignment']['statements'])
assert set(meta['status']['axioms']) == set(config['permitted_axioms'])
assert list(workflow['on']) == ['workflow_dispatch']
assert workflow['permissions'] == {'contents': 'read'}
assert job['uses'] == 'PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@' + sys.argv[1]
assert job['with']['pipeline_commit'] == sys.argv[1]
assert json.loads(job['with']['options'])['comparator_config_path'] == 'comparator.json'
_, issues = inspect_lean_sources(Path('.').resolve())
assert not issues, issues
assert repository_license_file(Path('.').resolve()).name == 'LICENSE'
print('Palomar metadata, source requirements, license file, alignment and workflow passed at', sys.argv[1])
PY
