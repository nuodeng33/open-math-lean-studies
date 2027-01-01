"""Source-only integration test of QCover and QuadForce."""
from pathlib import Path
from hashlib import sha256
import sys, subprocess, os, re, tempfile

if not __debug__:
    raise SystemExit("Do not use Python -O.")
import argparse
PINS={"mathlib":"58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf","plausible":"a8bf4891aaf66ddc65658bd750547a9bf92d24e9","LeanSearchClient":"bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c","importGraph":"f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4","proofwidgets":"b73b2425e20b658d63cd5ae2ed30be6348834470","aesop":"ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2","Qq":"18f91fdfbd847b5caa9f53cab0431d61a070bb7e","batteries":"18769424d1fbdc9c879be31a1c59d2f3aa5622b1","Cli":"34f029c3662d55f9d83b8231c636030769aaa555"}
by_pass=re.compile(rb'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|ofReduceBool|ofReduceNat|sorryAx|run_cmd|run_tac)\b')
ROOT=Path(__file__).resolve().parent
FLAGS=['--trust=0','-j1','-DwarningAsError=true']
ALLOWED={'propext','Classical.choice','Quot.sound'}
MODULES=["QCoverData","QCoverForm","QCoverMatrix","QCoverGrid","QCoverPull","QCoverOutput","QuadForceForm","QuadForcePair","QuadForceOperator","QuadForceEquivariant","QuadForceTest","QuadForceValues","QuadForceScalar","QuadForceFrame","QuadForceSpan","QuadForceApply","QuadForceInvariant","QuadForceTrace","QuadForceContract","QuadForceBilinear","QuadForceTwo","QuadForceIrreducible","QuadForceMain","QCoverToQuad","QCrossAudit"]
SOURCES={"QCoverData":"3544620fae1163a56f1b6367ba4f70a89227b57480a04a78c1f084b8d6ffb3f6","QCoverForm":"94c640b4fcf4902fdbfa764d8c1457a30e4e5d350ed1de2c853d7459f18e3d3f","QCoverMatrix":"ec1bf427aaa36dde92eb97c58b6dd341e21ed246dabfba3a2d77d5aa7d360a38","QCoverGrid":"82926073089ba3c8d3caaa707c56a97cc0c542c3fceb8940c71fdfde49bacda7","QCoverPull":"73fa29a585c70f061184b9614f05b72d73ba3ec330e1f5834de9cf4568ce4b1f","QCoverOutput":"9986d236bf9de4e80f52c3f0d681c284e61bf1bc7b476c5ea258bbbde0595895","QuadForceForm":"164f851403a1a664087f10366c151e1a1e3035a5601ab720978903cc88583b17","QuadForcePair":"2692a50e23c2ed900f5714ed3a4ef93909d48d24049456cc8f7911b82270a07d","QuadForceOperator":"48d2ecb8503bde488be6b45aaf554913d1a6b4ae56d59b87659b06f813cb5c4e","QuadForceEquivariant":"2a930dc55f23d7e057709c2738ee6efef22b0e485a2cd8cf0bff04403ae8d789","QuadForceTest":"11b01eb164ebeb1f94971ff39e95bf97ecaa5b53b1363da41b2230599bfc43c1","QuadForceValues":"ec70aee9a460c661b627938c7cc630356d87c78575f33a93bdc46412d28cc5c7","QuadForceScalar":"3cac8443a453793b94cecea6eca68bf1d59ab282678dc4540ac9001b54bf4850","QuadForceFrame":"df59c505afe0e33f17369c16bb36e8aafbfc23c19f86c41b26c1b01e7a95abdc","QuadForceSpan":"fc1d8a1340996f9931419c99ec8f03217a88806fef0c85cca74f5212096f4a30","QuadForceApply":"1e7d36511365740e66b65d644b0866dffd7be72ae05ffac2c2acff72cb7dbf79","QuadForceInvariant":"6853bb581f3513e7c0b1719fa297a6190571acd09b9612253d1a09e879152900","QuadForceTrace":"c4f9c89adc52bfa501630a928a6e8baf43995dee5dadc60e6fc86f418dbbb738","QuadForceContract":"04539a45d2551e602a9ba9f3aefc1ee206a070bd2bf089366f35aab33e6c7f82","QuadForceBilinear":"f13757eff0130d8d86e67b8baaf3a3894bf1950d2e0302be0bd46dccf10d148c","QuadForceTwo":"81620db223fc62717455aedbfd604b121e1145fb9f6a73f62c77337f98b1fa3f","QuadForceIrreducible":"f95cb8f88b0310460b382a2cf35c180816a758331fd8f9a6d6244f56c2dbfa33","QuadForceMain":"f41e5b55a56677095abae49b8ebb7a5bead729d9d6da4dead55c13d6843a51a0"}
AUDITED=["QCover.Data.passage","QCover.Data.full","QCover.Data.port","QuadForce.four_forces"]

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
    body = (ROOT/'QCROSSPATHS.txt').read_bytes()
    wants = re.findall(r'^  proofChain env \x60\x60([\w.]+) \x60\x60([\w.]+)$',body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 8
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = run([lean,*FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,default=ROOT.parent/'Lean/.lake/packages')
    ap.add_argument('--cover',type=Path,required=True)
    ap.add_argument('--quad',type=Path,required=True)
    args=ap.parse_args()
    packages=args.packages.resolve(strict=True)
    libraries=[]
    for name,rev in PINS.items():
        folder=packages/name
        assert subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip()==rev,name
        lib=folder/'.lake/build/lib/lean'
        if not lib.is_dir():
            assert name=='Cli'
            continue
        assert all(not (lib/(m.replace('.','/')+'.olean')).exists() for m in MODULES)
        libraries.append(lib)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='qcross_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            if name in SOURCES:
                src=args.quad if name.startswith('QuadForce') else args.cover
                body=(src/rel).read_bytes()
                assert sha256(body).hexdigest()==SOURCES[name],name
            else:
                body=(ROOT/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='QCrossAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh QCrossAudit',flush=True)
        print(run([checker,'--verbose','--fresh','QCrossAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
