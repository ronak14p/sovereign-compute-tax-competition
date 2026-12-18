"""Collect all local theorems and validate the kernel dependency report."""
from pathlib import Path
import re
import subprocess

files = [Path('ComputeTaxCompetition.lean'), *sorted(Path('ComputeTaxCompetition').rglob('*.lean'))]
names = []
for file in files:
    src = file.read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|partial|opaque|set_option)\b|@\[', src):
        raise ValueError(file)
    # Fail closed on attributes, private names and unfamiliar declaration syntax.
    declared = re.findall(r"^[ \t]*(?:theorem|lemma)\s+(\w+)(?=\s|:)", src, re.M)
    if len(declared) != len(re.findall(r'\b(?:theorem|lemma)\b', src)):
        raise ValueError(f'Unrecognized theorem or lemma syntax in {file}')
    names.extend(declared)
assert len(names) == len(set(names)) > 0
report = Path('Audit.lean')
report.write_text('import ComputeTaxCompetition\n' + ''.join(
    f'#print axioms ComputeTaxCompetition.{name}\n' for name in names))
run = subprocess.run(['nice','-n','15','lake','env','lean',str(report)], stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT, text=True)
Path('lean_check.log').write_text(run.stdout)
run.check_returncode()
allowed = {'propext','Classical.choice','Quot.sound'}
assert not re.search('warning|error', run.stdout, re.I)
for name in names:
    pattern = rf"'ComputeTaxCompetition\.{name}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    match = re.search(pattern, run.stdout)
    assert match, name
    if match[1]:
        assert set(re.split(r',\s*', match[1])) <= allowed, name
print(f'PASS {len(names)} theorem dependency reports')
