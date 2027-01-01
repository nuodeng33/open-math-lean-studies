"""EightCore - finite integer bounds for the normalized 420 signature tests."""
from pathlib import Path
from hashlib import sha256
import sys, subprocess, os, re, tempfile

if not __debug__:
    raise SystemExit("Do not use Python -O.")
by_pass=re.compile(rb'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|ofReduceBool|ofReduceNat|sorryAx|run_cmd|run_tac)\b')
ROOT=Path(__file__).resolve().parent
FLAGS=['--trust=0','-j1','-DwarningAsError=true']
ALLOWED={'propext','Classical.choice','Quot.sound'}
MODULES=["EightCoreBase","EightCoreData0","EightCoreData1","EightCoreData2","EightCoreData3","EightCoreShort","EightCoreResult","EightCoreNormalized","EightCoreAudit"]
AUDITED=["EightCore.from_block","EightCore.residue_change","EightCore.total_change","EightCore.interval","EightCore.merge","EightCore.block0","EightCore.block1","EightCore.block2","EightCore.block3","EightCore.block4","EightCore.block5","EightCore.block6","EightCore.block7","EightCore.block8","EightCore.block9","EightCore.block10","EightCore.block11","EightCore.block12","EightCore.block13","EightCore.block14","EightCore.block15","EightCore.block16","EightCore.block17","EightCore.block18","EightCore.block19","EightCore.block20","EightCore.block21","EightCore.block22","EightCore.block23","EightCore.block24","EightCore.block25","EightCore.block26","EightCore.block27","EightCore.block28","EightCore.block29","EightCore.block30","EightCore.block31","EightCore.tested0","EightCore.block32","EightCore.block33","EightCore.block34","EightCore.block35","EightCore.block36","EightCore.block37","EightCore.block38","EightCore.block39","EightCore.block40","EightCore.block41","EightCore.block42","EightCore.block43","EightCore.block44","EightCore.block45","EightCore.block46","EightCore.block47","EightCore.block48","EightCore.block49","EightCore.block50","EightCore.block51","EightCore.block52","EightCore.block53","EightCore.block54","EightCore.block55","EightCore.block56","EightCore.block57","EightCore.block58","EightCore.block59","EightCore.block60","EightCore.block61","EightCore.block62","EightCore.block63","EightCore.tested1","EightCore.block64","EightCore.block65","EightCore.block66","EightCore.block67","EightCore.block68","EightCore.block69","EightCore.block70","EightCore.block71","EightCore.block72","EightCore.block73","EightCore.block74","EightCore.block75","EightCore.block76","EightCore.block77","EightCore.block78","EightCore.block79","EightCore.block80","EightCore.block81","EightCore.block82","EightCore.block83","EightCore.block84","EightCore.block85","EightCore.block86","EightCore.block87","EightCore.block88","EightCore.block89","EightCore.block90","EightCore.block91","EightCore.block92","EightCore.block93","EightCore.block94","EightCore.block95","EightCore.tested2","EightCore.block96","EightCore.block97","EightCore.block98","EightCore.block99","EightCore.block100","EightCore.block101","EightCore.block102","EightCore.block103","EightCore.block104","EightCore.block105","EightCore.block106","EightCore.block107","EightCore.block108","EightCore.block109","EightCore.block110","EightCore.block111","EightCore.block112","EightCore.block113","EightCore.block114","EightCore.block115","EightCore.block116","EightCore.block117","EightCore.block118","EightCore.block119","EightCore.block120","EightCore.block121","EightCore.block122","EightCore.block123","EightCore.block124","EightCore.block125","EightCore.block126","EightCore.block127","EightCore.tested3","EightCore.short_pairs","EightCore.short_joint","EightCore.table","EightCore.large_test","EightCore.min_score","EightCore.residue_pos","EightCore.no_pair","EightCore.gaps_comm","EightCore.common_unit","EightCore.no_opposite","EightCore.no_double","EightCore.index_short","EightCore.label_residue","EightCore.unpack_index","EightCore.normalized_minimum","EightCore.normalized_pair","EightCore.normalized_opposite","EightCore.normalized_double","EightCore.one_slot_control","EightCore.normalized_average","EightCore.normalized_three"]

def run(cmd, cwd, env):
    p=subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,capture_output=True,
                     encoding='utf8',errors='replace')
    if p.returncode:
        print(p.stdout,p.stderr,flush=True)
        raise RuntimeError('command failed '+str(cmd[0])+' '+str(p.returncode))
    return p.stdout+p.stderr

def check_audit(txt):
    seen=set()
    for name,raw in re.findall(r"^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",txt,re.M):
        assert name not in seen,name
        assert {x.strip() for x in raw.split(',') if x.strip()}<=ALLOWED, (name,raw)
        seen.add(name)
    assert seen==set(AUDITED),seen^set(AUDITED)
    print('Axiom audit PASS:',len(seen),'declarations',flush=True)


def inspect_paths(dest, env, lean):
    # This read-only observer is run separately. No theorem imports it.
    body = (ROOT/'PATHS.txt').read_bytes()
    wants = re.findall(r'^  proofChain env \x60\x60([\w.]+) \x60\x60([\w.]+)$',body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 138
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = run([lean,*FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    libraries=[]
    assert set(p.stem for p in ROOT.glob('*.lean')) == set(MODULES)
    print('No external Lean packages. Standard Lean 4.37.1 environment only.')
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='eight_core_', dir=ROOT) as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            body=(ROOT/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='EightCoreAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh EightCoreAudit',flush=True)
        print(run([checker,'--verbose','--fresh','EightCoreAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
