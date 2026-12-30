"""Exact resource profiles for dyadic Fermat tuple assembly."""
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
CELLCOST=["KSFinalCcCut","KSFinalCcFlux","KSFinalCcPad","KSFinalCcPacket","KSFinalCcTrim","KSFinalCcPlan","KSFinalCcRun","KSFinalCcRealize","KSFinalCcCanonical","KSFinalCcProfile","KSFinalCcMonotone","KSFinalCcSlice","KSFinalCcStep","KSFinalCcLayer","KSFinalCcBoundary","KSFinalCcPeak","KSFinalCcLeaves","KSFinalCcCrown","KSFinalCcCeiling","KSFinalCellCostCheck"]
FOLDERS={"ChordOrder":"Chord","ChordDigit":"Chord","ChordCentre":"Chord","ChordShift":"Chord","ChordWord":"Chord","ChordErase":"Chord","ChordRead":"Chord","KSFinalDyTaylor":"Dyadic","KSFinalDyErase":"Dyadic","KSFinalDyTree":"Dyadic","KSFinalDyThree":"Dyadic","KSFinalDyUniversal":"Dyadic","KSFinalDyLevels":"Dyadic","KSFinalDyEndpoint":"Dyadic","KSFinalDyBranches":"Dyadic","KSFinalDyEight":"Dyadic","KSFinalDyFirst":"Dyadic","KSFinalDyFour":"Dyadic","KSFinalDyAlphabet":"Dyadic","KSFinalDyAssembly":"Dyadic","KSFinalDyNormal":"Dyadic","KSFinalDyFlat":"Dyadic","KSFinalDySelf":"Dyadic","KSFinalDyShift":"Dyadic","KSFinalDyQuartet":"Dyadic","KSFinalDyRadix":"Dyadic","KSFinalDyAnti":"Dyadic","KSFinalDyFold":"Dyadic","KSFinalDyInject":"Dyadic","KSFinalDyCyclic":"Dyadic","KSFinalDyScan":"Dyadic","KSFinalDySpectrum":"Dyadic","KSFinalDyEnumeration":"Dyadic","KSFinalDyAngle":"Dyadic","KSFinalDyBound":"Dyadic","KSFinalDyHodge":"Dyadic","KSFinalCcCut":"CellCost","KSFinalCcFlux":"CellCost","KSFinalCcPad":"CellCost","KSFinalCcPacket":"CellCost","KSFinalCcTrim":"CellCost","KSFinalCcPlan":"CellCost","KSFinalCcRun":"CellCost","KSFinalCcRealize":"CellCost","KSFinalCcCanonical":"CellCost","KSFinalCcProfile":"CellCost","KSFinalCcMonotone":"CellCost","KSFinalCcSlice":"CellCost","KSFinalCcStep":"CellCost","KSFinalCcLayer":"CellCost","KSFinalCcBoundary":"CellCost","KSFinalCcPeak":"CellCost","KSFinalCcLeaves":"CellCost","KSFinalCcCrown":"CellCost","KSFinalCcCeiling":"CellCost","KSFinalCellCostCheck":"CellCost"}
MODULES=list(FOLDERS)
CHECKS={}
CELLCOSTAUDIT=["KSFinal.CellCost.Key","KSFinal.CellCost.gate","KSFinal.CellCost.delta","KSFinal.CellCost.charge","KSFinal.CellCost.flux","KSFinal.CellCost.read_atom","KSFinal.CellCost.opp_cost","KSFinal.CellCost.free_charge","KSFinal.CellCost.children","KSFinal.CellCost.parent_cost","KSFinal.CellCost.gate_flux","KSFinal.CellCost.Pad","KSFinal.CellCost.Pad.zero_flux","KSFinal.CellCost.Pad.scale","KSFinal.CellCost.Pad.total","KSFinal.CellCost.Compatible","KSFinal.CellCost.Compatible.refl","KSFinal.CellCost.Compatible.flip","KSFinal.CellCost.Compatible.trans","KSFinal.CellCost.Compatible.add","KSFinal.CellCost.Compatible.pad","KSFinal.CellCost.Compatible.same","KSFinal.CellCost.Counts","KSFinal.CellCost.output","KSFinal.CellCost.output_zero","KSFinal.CellCost.output_add","KSFinal.CellCost.output_one","KSFinal.CellCost.output_flux","KSFinal.CellCost.opposite_gates","KSFinal.CellCost.output_pad","KSFinal.CellCost.trim","KSFinal.CellCost.trim_fixed","KSFinal.CellCost.trim_add","KSFinal.CellCost.trim_atom","KSFinal.CellCost.trim_pad","KSFinal.CellCost.trim_gate","KSFinal.CellCost.Plan","KSFinal.CellCost.plan_pad","KSFinal.CellCost.plan_single","KSFinal.CellCost.Plan.add","KSFinal.CellCost.Plan.balance","KSFinal.CellCost.Plan.cancel","KSFinal.CellCost.trim_plan","KSFinal.CellCost.plan_of_makes","KSFinal.CellCost.Run","KSFinal.CellCost.Run.makes","KSFinal.CellCost.Run.plan","KSFinal.CellCost.Run.scale","KSFinal.CellCost.Run.total","KSFinal.CellCost.sum_delta","KSFinal.CellCost.run_output","KSFinal.CellCost.Pad.run","KSFinal.CellCost.Pad.remove","KSFinal.CellCost.Plan.run","KSFinal.CellCost.run_iff_plan","KSFinal.CellCost.live_run","KSFinal.CellCost.positive","KSFinal.CellCost.negative","KSFinal.CellCost.Plan.data","KSFinal.CellCost.Plan.canonical","KSFinal.CellCost.Plan.inflate","KSFinal.CellCost.canonical","KSFinal.CellCost.all_runs","KSFinal.CellCost.exact_runs","KSFinal.CellCost.profile","KSFinal.CellCost.profile_sum","KSFinal.CellCost.Run.excess","KSFinal.CellCost.unsigned","KSFinal.CellCost.Run.bound","KSFinal.CellCost.Run.tight","KSFinal.CellCost.budget","KSFinal.CellCost.Run.dominates","KSFinal.CellCost.optimum","KSFinal.CellCost.bill","KSFinal.CellCost.bill_mono","KSFinal.CellCost.weighted","KSFinal.CellCost.measure","KSFinal.CellCost.flux_eq","KSFinal.CellCost.measure_atom","KSFinal.CellCost.measure_pair","KSFinal.CellCost.leaf","KSFinal.CellCost.prior","KSFinal.CellCost.diff","KSFinal.CellCost.prior_empty","KSFinal.CellCost.prior_add","KSFinal.CellCost.diff_add","KSFinal.CellCost.same_layer","KSFinal.CellCost.step","KSFinal.CellCost.birth","KSFinal.CellCost.growth","KSFinal.CellCost.width","KSFinal.CellCost.edge","KSFinal.CellCost.start","KSFinal.CellCost.last_width","KSFinal.CellCost.predecessor","KSFinal.CellCost.start_eq","KSFinal.CellCost.start_nonneg","KSFinal.CellCost.start_each","KSFinal.CellCost.cost","KSFinal.CellCost.due","KSFinal.CellCost.reserve","KSFinal.CellCost.telescope","KSFinal.CellCost.edge_add","KSFinal.CellCost.due_add","KSFinal.CellCost.edge_atom","KSFinal.CellCost.due_atom","KSFinal.CellCost.due_le","KSFinal.CellCost.storage","KSFinal.CellCost.reserve_mono","KSFinal.CellCost.peak","KSFinal.CellCost.cost_sum","KSFinal.CellCost.cost_profile","KSFinal.CellCost.cost_nonneg","KSFinal.CellCost.leaves","KSFinal.CellCost.crown","KSFinal.CellCost.leaf_live","KSFinal.CellCost.crown_live","KSFinal.CellCost.crown_size","KSFinal.CellCost.leaf_val","KSFinal.CellCost.crown_makes","KSFinal.CellCost.leaf_flux","KSFinal.CellCost.crown_flux","KSFinal.CellCost.crown_profile","KSFinal.CellCost.number","KSFinal.CellCost.crown_cost","KSFinal.CellCost.every_gate","KSFinal.CellCost.nonzero","KSFinal.CellCost.ceiling","KSFinal.CellCost.lower_card","KSFinal.CellCost.four_bound"]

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
    assert len(set(wants)) == len(wants) == 100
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
    ap.add_argument('--chord',type=Path,default=ROOT.parent.parent/'Chord')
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
    assert ls == set(CELLCOST), ls ^ set(CELLCOST)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_cellcost_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder=(args.chord if FOLDERS[name]=='Chord' else ROOT.parent/FOLDERS[name])
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalCellCostCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==CELLCOSTAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalCellCostCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalCellCostCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
