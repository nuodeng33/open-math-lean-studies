"""A sharp index two saturation and its six dimensional sign certificate."""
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
DOUBLESOURCE=["KSFinalDbCenter","KSFinalDbQuotient","KSFinalDbSaturation","KSFinalDbSix","KSFinalDbSixCost","KSFinalDbSixRead","KSFinalDoubleSourceCheck"]
FOLDERS={"KSFinalHwWords":"HodgeWidth","KSFinalHwFace":"HodgeWidth","KSFinalHwPeel":"HodgeWidth","KSFinalHwClear":"HodgeWidth","KSFinalHwCriterion":"HodgeWidth","KSFinalHwChamber":"HodgeWidth","KSFinalHwPaths":"HodgeWidth","KSFinalHwCount":"HodgeWidth","KSFinalHwRay":"HodgeWidth","KSFinalHwGap":"HodgeWidth","KSFinalHwWeyl":"HodgeWidth","KSFinalHwPeriod":"HodgeWidth","KSFinalHwCube":"HodgeWidth","KSFinalUsLetters":"UniversalSource","KSFinalUsBands":"UniversalSource","KSFinalUsDemands":"UniversalSource","KSFinalUsFinite":"UniversalSource","KSFinalUsOptimal":"UniversalSource","KSFinalAsRoots":"AnySource","KSFinalAsLetters":"AnySource","KSFinalAsRead":"AnySource","KSFinalAsMirror":"AnySource","KSFinalAsDenominator":"AnySource","KSFinalAsAbsolute":"AnySource","KSFinalDbCenter":"DoubleSource","KSFinalDbQuotient":"DoubleSource","KSFinalDbSaturation":"DoubleSource","KSFinalDbSix":"DoubleSource","KSFinalDbSixCost":"DoubleSource","KSFinalDbSixRead":"DoubleSource","KSFinalDoubleSourceCheck":"DoubleSource"}
MODULES=list(FOLDERS)
CHECKS={}
DOUBLESOURCEAUDIT=["KSFinal.DoubleSource.Pure","KSFinal.DoubleSource.Central","KSFinal.DoubleSource.Rich","KSFinal.DoubleSource.rich","KSFinal.DoubleSource.central_fit","KSFinal.DoubleSource.central_all","KSFinal.DoubleSource.remove_center","KSFinal.DoubleSource.pure_twice","KSFinal.DoubleSource.null","KSFinal.DoubleSource.Residue","KSFinal.DoubleSource.residue","KSFinal.DoubleSource.exactness","KSFinal.DoubleSource.small_image","KSFinal.DoubleSource.cyclic_image","KSFinal.DoubleSource.FromCenters","KSFinal.DoubleSource.kill","KSFinal.DoubleSource.twice","KSFinal.DoubleSource.every_or_even","KSFinal.DoubleSource.alternatives","KSFinal.DoubleSource.Six.Axis","KSFinal.DoubleSource.Six.Row","KSFinal.DoubleSource.Six.Unit","KSFinal.DoubleSource.Six.mark","KSFinal.DoubleSource.Six.query","KSFinal.DoubleSource.Six.rows","KSFinal.DoubleSource.Six.mixed","KSFinal.DoubleSource.Six.marked","KSFinal.DoubleSource.Six.unit_mul","KSFinal.DoubleSource.Six.square","KSFinal.DoubleSource.Six.four","KSFinal.DoubleSource.Six.integral","KSFinal.DoubleSource.Six.inactive","KSFinal.DoubleSource.Six.axis","KSFinal.DoubleSource.Six.spin","KSFinal.DoubleSource.Six.axis_row","KSFinal.DoubleSource.Six.double","KSFinal.DoubleSource.Six.even_entries","KSFinal.DoubleSource.Six.width","KSFinal.DoubleSource.Six.lower","KSFinal.DoubleSource.Six.achieve","KSFinal.DoubleSource.Six.spectrum","KSFinal.DoubleSource.Six.empty","KSFinal.DoubleSource.Six.Weight","KSFinal.DoubleSource.Six.doubled","KSFinal.DoubleSource.Six.opposite","KSFinal.DoubleSource.Six.eval","KSFinal.DoubleSource.Six.Signed","KSFinal.DoubleSource.Six.one_block","KSFinal.DoubleSource.Six.two_blocks"]

def run(cmd, cwd, env):
    p=subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,capture_output=True,
                     encoding='utf8',errors='replace')
    if p.returncode:
        print(p.stdout,p.stderr,flush=True)
        raise RuntimeError('command failed '+str(cmd[0])+' '+str(p.returncode))
    return p.stdout+p.stderr

def check_audit(txt, declared):
    seen=set()
    for name,raw in re.findall(r"^'([\w.']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",txt,re.M):
        assert name not in seen,name
        assert {x.strip() for x in raw.split(',') if x.strip()}<=ALLOWED, (name,raw)
        seen.add(name)
    assert seen==set(declared),seen^set(declared)
    print('Axiom audit PASS:',len(seen),'declarations',flush=True)


def inspect_paths(dest, env, lean):
    # This read-only observer is run separately. No theorem imports it.
    body = (ROOT/'PATHS.txt').read_bytes()
    wants = re.findall(r"^  proofChain env \x60\x60([\w.']+) \x60\x60([\w.']+)$",body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 44
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = run([lean,*FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,default=ROOT.parent.parent/'Lean/.lake/packages')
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
    ls={m.stem for m in ROOT.glob('KSFinal*.lean')}
    assert ls == set(DOUBLESOURCE), ls ^ set(DOUBLESOURCE)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_doublesource_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder=ROOT.parent/FOLDERS[name]
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalDoubleSourceCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==DOUBLESOURCEAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalDoubleSourceCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalDoubleSourceCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
