"""Replay the degree flow and finite lifting argument in a clean directory."""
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
MODULES=["NineEdges","NineCuts","NineData","NineMinor","NineCompute","NineLift","NineProbe","KSFullTwoDiff","KSFullBlocks","KSFullFiltered","KSFullIdempotents","KSFullComposition","KSFullCorrect","KSFullFiniteMC","KSFullGridSigns","KSFullGridProducts","KSFullIntegrate","KSFullGreen","KSFullLabels","KSFullStrict","KSFullBranches","KSFullTower","KSFullMultiplicity","KSFullEuler","KSFullRank","KSFullTowerAudit"]
AUDITED=["NineTable.grading","NineTable.connect","NineTable.incidence","NineTable.weakCut","NineTable.zeroCut","NineTable.netFormula","NineTable.strictCut","NineTable.posL","NineTable.posR","NineTable.balance","NineTable.allCuts","NineTable.row0","NineTable.row1","NineTable.row2","NineTable.row3","NineTable.row4","NineTable.row5","NineTable.row6","NineTable.row7","NineTable.allGood","NineTable.both","NineTable.normBound","NineTable.masses","NineTable.signCount","NineTable.readings","NineTable.strictFromMinors","NineTable.quadraticReal","NineTable.notZero","NineTable.signedDiamond","NineTable.massTotal","NineTable.probeTotal","NineTable.unitMass","NineTable.unitProbe","NineTable.unscaledRank","KSTower.Pair.pick","KSTower.Pair.changedClass","KSTower.Pair.normalized","KSTower.Pair.curvatureType","KSTower.Pair.bianchi","KSTower.Pair.curvaturePreimage","KSTower.Pair.step","KSTower.atMap","KSTower.evenMap","KSTower.oddMap","KSTower.Pair.block_d","KSTower.Pair.block_δ","KSTower.pureLayer","KSTower.layer_exact","KSTower.layer_mem","KSTower.map_layer","KSTower.weight.ord","KSTower.weight.mapBy","KSTower.weight.add","KSTower.order.mono","KSTower.order.add","KSTower.order.sub","KSTower.order.mapBy","KSTower.order.mul","KSTower.order.lower","KSTower.Corners.atCut","KSTower.Corners.always","KSTower.Corners.left","KSTower.Corners.right","KSTower.Corners.orderCut","KSTower.Corners.weightCut","KSTower.Corners.cutZero","KSTower.Corners.cut_d","KSTower.Corners.cut_delta","KSTower.Corners.cut_dd","KSTower.Corners.plus","KSTower.Corners.minus","KSTower.Corners.offDiagonal","KSTower.Corners.times","KSTower.Corners.actualProduct","KSTower.Corners.actualComponent","KSTower.Corners.take_d","KSTower.Corners.take_delta","KSTower.Corners.curvature","KSTower.Corners.flat","KSTower.Pair.chooseJoint","KSTower.Pair.bianchiOrder","KSTower.Pair.correctOne","KSTower.Pair.improve","KSTower.Pair.jet","KSTower.Pair.finiteMC","KSTower.Pair.retain","KSGrid.signedArrows","KSGrid.signedSupport","KSGrid.layerStep","KSGrid.heightBound","KSGrid.levelsBound","KSGrid.leftCancellation","KSGrid.rightCancellation","KSGrid.entryL","KSGrid.entryR","KSGrid.tableWeight","KSGrid.paths","KSGrid.laneProducts","KSGrid.turnProducts","KSGrid.crossProducts","KSGrid.obstruction","KSGrid.primary","KSGrid.integrate","KSTower.Green.primitiveD","KSTower.Green.primitiveDelta","KSGrid.constantRoot","KSGrid.onto","KSGrid.cardPart","KSGrid.countParts","KSGrid.branchCount","KSGrid.uniform","KSGrid.tally","KSGrid.bitMono","KSGrid.descends","KSGrid.compare","KSGrid.nonconstant","KSGrid.weightedStrict","KSGrid.raises","KSGrid.step_nontrivial","KSGrid.originalArrows","KSGrid.Pieces.passComponent","KSGrid.Pieces.classChange","KSGrid.Pieces.nonzero","KSGrid.Pieces.strict","KSGrid.Pieces.liftArrows","KSGrid.realize","KSGrid.indices","KSGrid.geometryCounts","KSGrid.geometryTotal","KSGrid.euler0","KSGrid.euler1","KSGrid.euler2","KSGrid.euler3","KSGrid.euler4","KSGrid.euler5","KSGrid.euler6","KSGrid.euler7","KSGrid.checkedEuler","KSGrid.multiplicities","KSGrid.allRanks","KSGrid.labelCount","KSGrid.denominator","KSGrid.actualTotal","KSGrid.negative","KSGrid.finiteLift"]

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
    assert len(set(wants)) == len(wants) == 61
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
    ap.add_argument('--nine',type=Path,default=ROOT.parent/'Nine')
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
    with tempfile.TemporaryDirectory(prefix='ksfull_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        direct = {}
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder = args.nine if name.startswith('Nine') else ROOT
            body=(folder/rel).read_bytes()
            direct[name]={n for n in re.findall(r'^import ([\w.]+)\s*$',body.decode('utf-8-sig'),re.M)
                          if n in MODULES}
            assert direct[name] <= direct.keys() - {name}, (name,direct[name])
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='KSFullTowerAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        active=set()
        remain=['KSFullTowerAudit']
        while remain:
            key=remain.pop()
            if key in active:
                continue
            active.add(key)
            remain.extend(direct[key])
        assert active==set(MODULES),active^set(MODULES)
        print('Local import closure PASS:',len(active),'modules',flush=True)
        print('leanchecker --fresh KSFullTowerAudit',flush=True)
        print(run([checker,'--verbose','--fresh','KSFullTowerAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
