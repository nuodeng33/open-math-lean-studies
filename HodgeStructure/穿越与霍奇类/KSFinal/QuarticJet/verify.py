"""Graph-chart equations for a family of quartic surfaces and a peak test under P0 and P1."""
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
QUARTICJET=["KSFinalQjEquation","KSFinalQjRead","KSFinalQjNil","KSFinalQjCriterion","KSFinalQjJacobian","KSFinalQjJet","KSFinalQjReadout","KSFinalQjVariation","KSFinalQjTransverse","KSFinalQjAll","KSFinalQuarticJetCheck"]
FOLDERS={"StructureCompetition.Basic":"book","StructureCompetition.MenuError":"book","StructureCompetition.FiniteCover":"book","StructureCompetition.OpenLocus":"book","StructureCompetition.Components":"book","StructureCompetition.Presentation":"book","StructureCompetition.StableCore.Glaeser":"book","StructureCompetition.NormRobustness":"book","StructureCompetition.StableCore.CoreEquivalence":"book","KSFinalQjEquation":"QuarticJet","KSFinalQjRead":"QuarticJet","KSFinalQjNil":"QuarticJet","KSFinalQjCriterion":"QuarticJet","KSFinalQjJacobian":"QuarticJet","KSFinalRjBasic":"RamifiedJet","KSFinalRjOrder":"RamifiedJet","KSFinalQjJet":"QuarticJet","KSFinalRjTower":"RamifiedJet","KSFinalRjSharp":"RamifiedJet","KSFinalRjMenu":"RamifiedJet","KSFinalRjFamily":"RamifiedJet","KSFinalRjTight":"RamifiedJet","KSFinalRjMinimum":"RamifiedJet","KSFinalRjSlots":"RamifiedJet","KSFinalRjCap":"RamifiedJet","SupportPlane":"Support","SupportLocus":"Support","SupportMenu":"Support","TurnBook":"Turn","KSFinalReBasic":"RamifiedEight","KSFinalRePack":"RamifiedEight","KSFinalReBridge":"RamifiedEight","KSFinalReLower":"RamifiedEight","KSFinalRePeak":"RamifiedEight","KSFinalReTable":"RamifiedEight","KSFinalReIntrinsic":"RamifiedEight","KSFinalRePareto":"RamifiedEight","KSFinalRePresent":"RamifiedEight","KSFinalReShadow":"RamifiedEight","KSFinalQjReadout":"QuarticJet","KSFinalQjVariation":"QuarticJet","KSFinalQjTransverse":"QuarticJet","KSFinalQjAll":"QuarticJet","KSFinalQuarticJetCheck":"QuarticJet"}
MODULES=list(FOLDERS)
CHECKS={}
QUARTICJETAUDIT=["KSFinal.QuarticJet.F","KSFinal.QuarticJet.fixed_line","KSFinal.QuarticJet.central_line","KSFinal.QuarticJet.restricted","KSFinal.QuarticJet.linePoly","KSFinal.QuarticJet.expand_line","KSFinal.QuarticJet.Coefficients","KSFinal.QuarticJet.read_line","KSFinal.QuarticJet.vanish_line","KSFinal.QuarticJet.nil_power","KSFinal.QuarticJet.nil_cubic","KSFinal.QuarticJet.nil_pair","KSFinal.QuarticJet.Lift","KSFinal.QuarticJet.unique_lift","KSFinal.QuarticJet.same_line","KSFinal.QuarticJet.exact_order","KSFinal.QuarticJet.smooth_block","KSFinal.QuarticJet.jacobianLine","KSFinal.QuarticJet.jacobian_misses","KSFinal.QuarticJet.first_term","KSFinal.QuarticJet.vertical","KSFinal.QuarticJet.horizontal","KSFinal.QuarticJet.allowed","KSFinal.QuarticJet.allowed_eq","KSFinal.QuarticJet.exact_table","KSFinal.QuarticJet.intrinsic_gap","KSFinal.QuarticJet.binary","KSFinal.QuarticJet.partials","KSFinal.QuarticJet.binary_delta","KSFinal.QuarticJet.fix_product","KSFinal.QuarticJet.fix_four","KSFinal.QuarticJet.variation","KSFinal.QuarticJet.curve","KSFinal.QuarticJet.on_diagonal","KSFinal.QuarticJet.central_misses","KSFinal.QuarticJet.second_coeff","KSFinal.QuarticJet.no_change","KSFinal.QuarticJet.horizontal_line","KSFinal.QuarticJet.CanR","KSFinal.QuarticJet.CanM","KSFinal.QuarticJet.canR_iff","KSFinal.QuarticJet.canM_iff","KSFinal.QuarticJet.quartic_missed"]

REV='fe18309ba63388af480aa1ebd3190139ce9bdd05'
PREFIX='StructureCompetition/Lean/'
def source(name, repo, sources):
    rel=name.replace('.','/')+'.lean'
    d=FOLDERS[name]
    if d=='book':
        return subprocess.check_output(['git','-C',str(repo),'show',REV+':'+PREFIX+rel])
    if d in ('Chord','Support','Turn'):
        return (sources/d/rel).read_bytes()
    return (ROOT.parent/d/rel).read_bytes()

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
    assert len(set(wants)) == len(wants) == 85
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
    ap.add_argument('--sources',type=Path,default=ROOT.parent.parent)
    ap.add_argument('--repo',type=Path,default=ROOT.parents[2])
    args=ap.parse_args()
    repo=args.repo.resolve(strict=True)
    print('monograph',REV,flush=True)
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
    assert ls == set(QUARTICJET), ls ^ set(QUARTICJET)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_quarticjet_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            body=source(name,repo,args.sources)
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalQuarticJetCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==QUARTICJETAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalQuarticJetCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalQuarticJetCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
