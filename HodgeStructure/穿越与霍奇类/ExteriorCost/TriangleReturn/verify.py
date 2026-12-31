"""Sharp contraction bound and equality for arbitrary finite-dimensional real symmetric cubics.
Rebuild from source with pinned packages. No geometric hypotheses as axioms.
"""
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
BASE={"CubicEdge":"81e85686e7b3cc716929c7e7d7d1a538eecce6089d42ceee53234acf2dcf8b37","CubicArrays":"20751b37a6c3cf1114d691584a94f14cbef07bc096cfd59a80a1ada6b86d6782","CubicLink":"f61a57c51557263ed4d19168dd540a93b485c3c943e49ed0d2470c8ccd482475","CubicGate":"094b2ad565b5cccf9297d2557448f6fb4dbf6ec65db444029364099fd60e112a","CubicCritical":"a9f7c8dda9e6da43da6d2bb2e9639c3d1399c96d428bf1325db1d4c55c78df6b"}
MODULES=["TriangleArray","TriangleRead","TriangleResidual","TriangleTerms","TriangleNorms","TriangleBounds","TriangleSecond","TriangleFirst","TriangleMain","TriangleShape","TriangleExact","TriangleProduct","TriangleBasis","TriangleSlice","TriangleAxes","TriangleSort","TrianglePeak","TriangleCoordinates","TriangleMaximum","TriangleScale","TriangleSharp","TriangleEquality","TriangleSurface","TriangleAudit"]
AUDITED=["TriangleReturn.Cube","TriangleReturn.gram","TriangleReturn.graph","TriangleReturn.energy","TriangleReturn.diag","TriangleReturn.column","TriangleReturn.gramMass","TriangleReturn.diagPair","TriangleReturn.diagVS","TriangleReturn.gramHead","TriangleReturn.gramHeadRow","TriangleReturn.gramSwap","TriangleReturn.gramRowRow","TriangleReturn.vMass","TriangleReturn.cubic","TriangleReturn.rowMass","TriangleReturn.normColumn","TriangleReturn.graphHead","TriangleReturn.weightedRow","TriangleReturn.graphRow","TriangleReturn.adjoin","TriangleReturn.resid","TriangleReturn.headMass","TriangleReturn.rowTotal","TriangleReturn.normResid","TriangleReturn.mixedRows","TriangleReturn.lowRows","TriangleReturn.normAdjoin","TriangleReturn.cubicAdjoin","TriangleReturn.innerVec","TriangleReturn.mixed","TriangleReturn.innerCube","TriangleReturn.innerMass","TriangleReturn.innerDiag","TriangleReturn.quadDiag","TriangleReturn.graphResid","TriangleReturn.graphSecond","TriangleReturn.v_nn","TriangleReturn.e_nn","TriangleReturn.Names","TriangleReturn.named","TriangleReturn.Names.bound","TriangleReturn.dBound","TriangleReturn.Names.diag","TriangleReturn.Names.quad","TriangleReturn.Names.vec","TriangleReturn.flat","TriangleReturn.normFlat","TriangleReturn.Names.mix","TriangleReturn.Names.cube","TriangleReturn.Names.total","TriangleReturn.Names.second","TriangleReturn.clash","TriangleReturn.Names.secondBound","TriangleReturn.cubicFloor","TriangleReturn.wtFloor","TriangleReturn.rowFloor","TriangleReturn.poly1","TriangleReturn.poly2","TriangleReturn.heavy","TriangleReturn.positiveHead","TriangleReturn.Names.massFloor","TriangleReturn.forceCone","TriangleReturn.forcePositive","TriangleReturn.Names.negativeHead","TriangleReturn.forceValue","TriangleReturn.zeroArray","TriangleReturn.zeroPlane","TriangleReturn.zeroCube","TriangleReturn.triangle","TriangleReturn.shape","TriangleReturn.triangleNorm","TriangleReturn.triangleZero","TriangleReturn.Peak","TriangleReturn.Peak.base","TriangleReturn.Peak.val","TriangleReturn.Peak.normal","TriangleReturn.Peak.sharp","TriangleReturn.Peak.extract","TriangleReturn.Tri","TriangleReturn.Plane","TriangleReturn.Symmetric","TriangleReturn.coords","TriangleReturn.linExpansion","TriangleReturn.linPair","TriangleReturn.bilPair","TriangleReturn.bilEqual","TriangleReturn.sliceGram","TriangleReturn.sliceEqual","TriangleReturn.gramCoord","TriangleReturn.evaluate","TriangleReturn.evalCoord","TriangleReturn.evalEqual","TriangleReturn.evalExpand","TriangleReturn.zeroOtherBasis","TriangleReturn.energyBasis","TriangleReturn.Perp","TriangleReturn.restrictB","TriangleReturn.sliceEnd","TriangleReturn.sliceEntry","TriangleReturn.symmetricEnd","TriangleReturn.eigens","TriangleReturn.axisCount","TriangleReturn.extendAxes","TriangleReturn.sliceBasis","TriangleReturn.relabel","TriangleReturn.chooseAxis","TriangleReturn.noEmpty","TriangleReturn.Top","TriangleReturn.tangentExpansion","TriangleReturn.tangentTest","TriangleReturn.fromAxes","TriangleReturn.fromAxes_val","TriangleReturn.applyChart","TriangleReturn.pureExpand","TriangleReturn.continuousPure","TriangleReturn.topIf","TriangleReturn.maximize","TriangleReturn.scaleSymm","TriangleReturn.scaleEnergy","TriangleReturn.scaleGram","TriangleReturn.scaleGraph","TriangleReturn.vanishScale","TriangleReturn.energyNN","TriangleReturn.Triangular","TriangleReturn.atPeak","TriangleReturn.quarter","TriangleReturn.nonzero","TriangleReturn.classify","TriangleReturn.elementary","TriangleReturn.elementaryValue","TriangleReturn.harmonic","TriangleReturn.harmonicSymmetric","TriangleReturn.harmonicChart","TriangleReturn.sharpExample","TriangleReturn.sharpTwo","TriangleReturn.sample","TriangleReturn.once","TriangleReturn.onceZero","TriangleReturn.sampleCost","TriangleReturn.sampleRead","TriangleReturn.sampleTail","TriangleReturn.sampleFormula","TriangleReturn.samplePositive","TriangleReturn.binary","TriangleReturn.binaryJump","TriangleReturn.binaryEdge"]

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
    ap.add_argument('--packages',type=Path,default=ROOT.parent/'Lean/.lake/packages')
    ap.add_argument('--base',type=Path,default=ROOT.parent/'CubicReturn')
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
        assert all(not (lib/(m.replace('.','/')+'.olean')).exists() for m in [*BASE,*MODULES])
        libraries.append(lib)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='triangle_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in [*BASE,*MODULES]:
            rel=name.replace('.','/')+'.lean'
            body=((args.base if name in BASE else ROOT)/rel).read_bytes()
            if name in BASE:
                assert sha256(body).hexdigest()==BASE[name], name
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='TriangleAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (base and local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Additional module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh TriangleAudit',flush=True)
        print(run([checker,'--verbose','--fresh','TriangleAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
