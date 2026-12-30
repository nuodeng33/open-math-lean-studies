"""Two-jet lift spaces and unattainability by weighted objectives."""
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
ARTINJETS=["KSFinalAjForms","KSFinalAjBasis","KSFinalAjShadow","KSFinalAjQuotient","KSFinalAjRow","KSFinalAjAdjust","KSFinalAjBound","KSFinalAjJoint","KSFinalAjChoose","KSFinalAjLeading","KSFinalAjTrailing","KSFinalAjRealize","KSFinalAjSteps","KSFinalAjPareto","KSFinalAjWeights","KSFinalAjTest","KSFinalAjSlots","KSFinalAjObserved","KSFinalAjNineteen","KSFinalAjCount","KSFinalArtinJetsCheck"]
FOLDERS={"CarryRank":"Carry","CarryLoss":"Carry","CarryPair":"Carry","CarryCentral":"Carry","CarrySplit":"Carry","CarryRetract":"Carry","CarryExact":"Carry","CarryJoint":"Carry","KSFinalAjForms":"ArtinJets","KSFinalAjBasis":"ArtinJets","KSFinalAjShadow":"ArtinJets","KSFinalAjQuotient":"ArtinJets","KSFinalAjRow":"ArtinJets","KSFinalAjAdjust":"ArtinJets","KSFinalAjBound":"ArtinJets","KSFinalAjJoint":"ArtinJets","KSFinalAjChoose":"ArtinJets","KSFinalAjLeading":"ArtinJets","KSFinalAjTrailing":"ArtinJets","KSFinalAjRealize":"ArtinJets","KSFinalAjSteps":"ArtinJets","KSFinalAjPareto":"ArtinJets","KSFinalAjWeights":"ArtinJets","KSFinalAjTest":"ArtinJets","KSFinalAjSlots":"ArtinJets","KSFinalAjObserved":"ArtinJets","KSFinalAjNineteen":"ArtinJets","KSFinalAjCount":"ArtinJets","KSFinalArtinJetsCheck":"ArtinJets"}
MODULES=list(FOLDERS)
CHECKS={}
ARTINJETSAUDIT=["KSFinal.ArtinJets.forms","KSFinal.ArtinJets.formsGroup","KSFinal.ArtinJets.Quad","KSFinal.ArtinJets.times","KSFinal.ArtinJets.times_comm","KSFinal.ArtinJets.square","KSFinal.ArtinJets.rank_one","KSFinal.ArtinJets.detects","KSFinal.ArtinJets.times_zero","KSFinal.ArtinJets.entries","KSFinal.ArtinJets.entries_inj","KSFinal.ArtinJets.array","KSFinal.ArtinJets.array_entry","KSFinal.ArtinJets.entries_onto","KSFinal.ArtinJets.tri","KSFinal.ArtinJets.dim_forms","KSFinal.ArtinJets.dim_quad","KSFinal.ArtinJets.shadow","KSFinal.ArtinJets.shadow_in","KSFinal.ArtinJets.shadow_bot","KSFinal.ArtinJets.vanishes","KSFinal.ArtinJets.restrictAlong","KSFinal.ArtinJets.restrict_apply","KSFinal.ArtinJets.restrict_inj","KSFinal.ArtinJets.descends","KSFinal.ArtinJets.residue_rank","KSFinal.ArtinJets.Row","KSFinal.ArtinJets.stage1","KSFinal.ArtinJets.obstruction","KSFinal.ArtinJets.stage2","KSFinal.ArtinJets.stage_two","KSFinal.ArtinJets.smaller","KSFinal.ArtinJets.compatible","KSFinal.ArtinJets.collapse","KSFinal.ArtinJets.adjustment","KSFinal.ArtinJets.adjustment_mem","KSFinal.ArtinJets.adjust_scale","KSFinal.ArtinJets.realize_change","KSFinal.ArtinJets.lift_criterion","KSFinal.ArtinJets.rank1","KSFinal.ArtinJets.bound","KSFinal.ArtinJets.total","KSFinal.ArtinJets.lost","KSFinal.ArtinJets.firstLoss","KSFinal.ArtinJets.nextLoss","KSFinal.ArtinJets.upper_dim","KSFinal.ArtinJets.rank_none","KSFinal.ArtinJets.line_dim","KSFinal.ArtinJets.clipped","KSFinal.ArtinJets.split_rank","KSFinal.ArtinJets.loss_cap","KSFinal.ArtinJets.sub_dim","KSFinal.ArtinJets.choose_inside","KSFinal.ArtinJets.quotient_map","KSFinal.ArtinJets.pairing_kernel","KSFinal.ArtinJets.Tail","KSFinal.ArtinJets.choose_row","KSFinal.ArtinJets.leading_row","KSFinal.ArtinJets.no_first","KSFinal.ArtinJets.trailing_row","KSFinal.ArtinJets.only_line","KSFinal.ArtinJets.feasible","KSFinal.ArtinJets.build","KSFinal.ArtinJets.dominates","KSFinal.ArtinJets.tri_step","KSFinal.ArtinJets.total_zero","KSFinal.ArtinJets.total_end","KSFinal.ArtinJets.step","KSFinal.ArtinJets.antitone","KSFinal.ArtinJets.strict","KSFinal.ArtinJets.ceiling","KSFinal.ArtinJets.gap","KSFinal.ArtinJets.Pareto","KSFinal.ArtinJets.Classified","KSFinal.ArtinJets.classify","KSFinal.ArtinJets.Classified.frontier","KSFinal.ArtinJets.winner","KSFinal.ArtinJets.invisible","KSFinal.ArtinJets.strict_bend","KSFinal.ArtinJets.Classified.hide","KSFinal.ArtinJets.Classified.first","KSFinal.ArtinJets.Classified.last","KSFinal.ArtinJets.Classified.hidden","KSFinal.ArtinJets.Classified.quota","KSFinal.ArtinJets.Classified.forced","KSFinal.ArtinJets.admitted","KSFinal.ArtinJets.pairs","KSFinal.ArtinJets.measured","KSFinal.ArtinJets.admit_left","KSFinal.ArtinJets.admit_right","KSFinal.ArtinJets.pair_left","KSFinal.ArtinJets.pair_right","KSFinal.ArtinJets.split_left","KSFinal.ArtinJets.split_right","KSFinal.ArtinJets.measured_iff","KSFinal.ArtinJets.physical","KSFinal.ArtinJets.model","KSFinal.ArtinJets.full","KSFinal.ArtinJets.nineteen","KSFinal.ArtinJets.amount","KSFinal.ArtinJets.numerical","KSFinal.ArtinJets.central","KSFinal.ArtinJets.nineteen_law","KSFinal.ArtinJets.nineteen_quota","KSFinal.ArtinJets.graph","KSFinal.ArtinJets.graph_inj","KSFinal.ArtinJets.all_values","KSFinal.ArtinJets.hidden_values","KSFinal.ArtinJets.count_values"]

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
    assert len(set(wants)) == len(wants) == 122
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
    ap.add_argument('--carry',type=Path,default=ROOT.parent.parent/'Carry')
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
    assert ls == set(ARTINJETS), ls ^ set(ARTINJETS)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_artinjets_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder=(args.carry if FOLDERS[name]=='Carry' else ROOT.parent/FOLDERS[name])
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalArtinJetsCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==ARTINJETSAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalArtinJetsCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalArtinJetsCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
