"""Rebuild local modules and check every named theorem with Lean 4.24.0."""
from pathlib import Path
import hashlib, os, re, subprocess, tempfile

base = Path(__file__).resolve().parent
if not (base/'MAISO8').is_dir():
    base = base.parents[1]/'Formal'
os.chdir(base)
names = ['Length827Grid','Length827Trap','Length827Bridge','Length827Orbit','ContactEncoding']
def run(args, env):
    p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env, encoding='utf8')
    if p.returncode or 'warning:' in p.stdout:
        raise SystemExit(p.stdout)
    return p.stdout

with tempfile.TemporaryDirectory() as raw:
    tmp = Path(raw)
    (tmp/'MAISO8').mkdir()
    env = dict(os.environ, LEAN_PATH=raw)
    version = run(['lean','--version'],env)
    if 'version 4.24.0,' not in version:
        raise SystemExit(version)
    print(version.strip(),flush=True)
    expected = []
    for mod in names:
        f = Path('MAISO8',mod+'.lean')
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.as_posix(),flush=True)
        s = f.read_text(encoding='utf8')
        if re.search(r'\b(sorry|admit|axiom|native_decide)\b',s):
            raise SystemExit('Review proof shortcuts in '+str(f))
        ns, = re.findall(r'^namespace (\w+)',s,re.M)
        expected += [ns+'.'+t for t in re.findall(r'^(?:theorem|lemma) (\w+)',s,re.M)]
        run(['lean','--trust=0','-j1','-o',str(tmp/f.with_suffix('.olean')),str(f)],env)
    if len(set(expected))!=53 or len(expected)!=53:
        raise SystemExit(f'Unexpected theorem inventory {len(expected)}')
    query=tmp/'Audit.lean'
    query.write_text(''.join('import MAISO8.'+m+'\n' for m in names)+
                     ''.join('#print axioms '+t+'\n' for t in expected),encoding='utf8')
    log=run(['lean','--trust=0','-j1',str(query)],env)
    print(log,end='')
    rows=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
    if sorted(t for t,_ in rows)!=sorted(expected):
        raise SystemExit('Missing, extra or duplicate axiom reports')
    for t,ax in rows:
        if ax and set(re.split(r',\s*',ax))-{'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('Unexpected dependency '+t)
    print('PASS: all 53 declarations checked with standard axioms only.')
