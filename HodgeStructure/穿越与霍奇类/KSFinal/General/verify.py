"""Arbitrary rank. Actual positive frames and arbitrary rational tensors."""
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
GENERAL=["KSFinalGShape","KSFinalGBracket","KSFinalGClosed","KSFinalGOpen","KSFinalGJets","KSFinalGLayers","KSFinalGGeneration","KSFinalGCoordinates","KSFinalGChart","KSFinalGRecovery","KSFinalGDomain","KSFinalGChartNorm","KSFinalGFrames","KSFinalGArrays","KSFinalGTensors","KSFinalGFirst","KSFinalGLower","KSFinalGExact","KSFinalGEleven","KSFinalGeneralCheck"]
MODULES=GENERAL
CHECKS={}
GENERALAUDIT=["KSFinal.Standard.Axis","KSFinal.Standard.Mat","KSFinal.Standard.a","KSFinal.Standard.b","KSFinal.Standard.c","KSFinal.Standard.e","KSFinal.Standard.Shape","KSFinal.Standard.cardinality","KSFinal.Standard.cases_axis","KSFinal.Standard.Shape.w","KSFinal.Standard.Shape.w_a","KSFinal.Standard.Shape.w_b","KSFinal.Standard.Shape.w_c","KSFinal.Standard.Shape.w_e","KSFinal.Standard.Shape.w_ne","KSFinal.Standard.Shape.rot","KSFinal.Standard.Shape.rot_flip","KSFinal.Standard.Shape.rot_self","KSFinal.Standard.br","KSFinal.Standard.closed","KSFinal.Standard.unit_prod","KSFinal.Standard.br_swap","KSFinal.Standard.br_scale","KSFinal.Standard.br_scale'","KSFinal.Standard.br_neg_left","KSFinal.Standard.br_neg_right","KSFinal.Standard.br_add","KSFinal.Standard.br_add'","KSFinal.Standard.Shape.same_start","KSFinal.Standard.Shape.unequal","KSFinal.Standard.Shape.rotations","KSFinal.Standard.Shape.in_rot","KSFinal.Standard.Shape.near","KSFinal.Standard.Shape.rot_closed","KSFinal.Standard.Shape.rotations_closed","KSFinal.Standard.undo_scale","KSFinal.Standard.continuous_form","KSFinal.Standard.attainable","KSFinal.Standard.attainable_closed","KSFinal.Standard.eventual_span","KSFinal.Standard.jet","KSFinal.Standard.jet.position","KSFinal.Standard.jet.direction","KSFinal.Standard.jet.add","KSFinal.Standard.jet.smul","KSFinal.Standard.jet.bracket","KSFinal.Standard.jet.isolate","KSFinal.Standard.Shape.same_end","KSFinal.Standard.Shape.chain","KSFinal.Standard.Shape.P","KSFinal.Standard.Shape.X","KSFinal.Standard.Shape.Y","KSFinal.Standard.Shape.Z","KSFinal.Standard.Shape.xp","KSFinal.Standard.Shape.yp","KSFinal.Standard.Shape.xxp","KSFinal.Standard.Shape.xyp","KSFinal.Standard.Shape.yxp","KSFinal.Standard.Shape.xz","KSFinal.Standard.Shape.complete_star","KSFinal.Standard.Shape.buddy","KSFinal.Standard.Shape.buddy_injective","KSFinal.Standard.Shape.detect_pair","KSFinal.Standard.Shape.layers","KSFinal.Standard.enough","KSFinal.Standard.Chart","KSFinal.Standard.off_one","KSFinal.Standard.coordinate_data","KSFinal.Standard.chart_exists","KSFinal.Standard.ia","KSFinal.Standard.ib","KSFinal.Standard.Chart.S","KSFinal.Standard.Chart.T","KSFinal.Standard.Chart.alpha","KSFinal.Standard.Chart.beta","KSFinal.Standard.Chart.xi","KSFinal.Standard.Chart.eta","KSFinal.Standard.Chart.xc","KSFinal.Standard.Chart.yc","KSFinal.Standard.Chart.reading","KSFinal.Standard.Chart.reading_rotation","KSFinal.Standard.Chart.by_parts","KSFinal.Standard.Chart.tail","KSFinal.Standard.Chart.continuous_tail","KSFinal.Standard.Chart.ac","KSFinal.Standard.Chart.bc","KSFinal.Standard.Chart.ae","KSFinal.Standard.Chart.be","KSFinal.Standard.Chart.expansion","KSFinal.Standard.Chart.high","KSFinal.Standard.Chart.centre_read","KSFinal.Standard.Chart.continuous_high","KSFinal.Standard.Chart.rest","KSFinal.Standard.Chart.continuous_rest","KSFinal.Standard.Chart.stepY","KSFinal.Standard.Chart.next_buddy","KSFinal.Standard.Chart.signal_read","KSFinal.Standard.Chart.generated","KSFinal.Standard.Chart.generated_le","KSFinal.Standard.Chart.generated_closed","KSFinal.Standard.Chart.in_generated","KSFinal.Standard.Chart.first_jet","KSFinal.Standard.Chart.jet_exists","KSFinal.Standard.Chart.all_small","KSFinal.Standard.Domain","KSFinal.Standard.Domain.invert_of_finite","KSFinal.Standard.Domain.jointMap","KSFinal.Standard.Domain.joint_detect","KSFinal.Standard.Domain.tied","KSFinal.Standard.Domain.Bundle","KSFinal.Standard.Domain.separate","KSFinal.Standard.Domain.nontrivial","KSFinal.Standard.Shape.dot","KSFinal.Standard.Shape.legal","KSFinal.Standard.Shape.liftQ","KSFinal.Standard.Shape.liftQ_val","KSFinal.Standard.Shape.turn","KSFinal.Standard.Shape.dot_scaled","KSFinal.Standard.Shape.turn_scaled","KSFinal.Standard.Frames","KSFinal.Standard.Frames.X","KSFinal.Standard.Frames.Y","KSFinal.Standard.Frames.legal","KSFinal.Standard.Chart.left","KSFinal.Standard.Chart.right","KSFinal.Standard.Chart.rawX","KSFinal.Standard.Chart.rawY","KSFinal.Standard.Chart.leftDen","KSFinal.Standard.Chart.rightDen","KSFinal.Standard.Chart.left_den","KSFinal.Standard.Chart.right_den","KSFinal.Standard.Chart.raw_normX","KSFinal.Standard.Chart.raw_normY","KSFinal.Standard.Chart.raw_perp","KSFinal.Standard.Chart.raw_turn","KSFinal.Standard.Chart.normal","KSFinal.Standard.Chart.eventually_normal","KSFinal.Standard.Chart.frames","KSFinal.Standard.Chart.normalized_turn","KSFinal.Standard.Chart.normal_nonzero","KSFinal.Standard.ArrayT","KSFinal.Standard.inSlot","KSFinal.Standard.action","KSFinal.Standard.slot_add","KSFinal.Standard.slot_scale","KSFinal.Standard.slot_same","KSFinal.Standard.slot_other","KSFinal.Standard.linearAction","KSFinal.Standard.linearTensor","KSFinal.Standard.twice_action","KSFinal.Standard.action_commutator","KSFinal.Standard.stabilizer_closed","KSFinal.Standard.liftArray","KSFinal.Standard.action_cast","KSFinal.Standard.Frames.detect","KSFinal.Standard.all_actions","KSFinal.Standard.Chart.joint_scalar","KSFinal.Standard.Chart.recover_reading","KSFinal.Standard.Chart.every_tensor","KSFinal.Standard.Chart.punctured","KSFinal.Standard.Vector","KSFinal.Standard.firstTensor","KSFinal.Standard.castVec","KSFinal.Standard.axis","KSFinal.Standard.Shape.turn_entry","KSFinal.Standard.Shape.first_value","KSFinal.Standard.Shape.first_killed","KSFinal.Standard.Shape.axis_dot","KSFinal.Standard.Shape.dot_symm","KSFinal.Standard.Shape.a_dot_b","KSFinal.Standard.Shape.axis_self","KSFinal.Standard.Shape.base_legal","KSFinal.Standard.Shape.dot_add","KSFinal.Standard.Shape.dot_scale","KSFinal.Standard.Shape.neg_other","KSFinal.Standard.Shape.tilt","KSFinal.Standard.Shape.tilt_legal","KSFinal.Standard.Shape.first_none","KSFinal.Standard.Shape.linearProbe","KSFinal.Standard.Shape.probe_apply","KSFinal.Standard.Frames.probe","KSFinal.Standard.Frames.missed","KSFinal.Standard.Frames.necessary","KSFinal.Standard.exact_domain","KSFinal.Standard.threshold","KSFinal.Standard.tied_law","KSFinal.Standard.field_law","KSFinal.Standard.rank_twenty_one","KSFinal.Standard.eleven_not_rat","KSFinal.Standard.simple_eleven","KSFinal.Standard.eleven_exists","KSFinal.Standard.one_eleven","KSFinal.Standard.eleven_rational","KSFinal.Standard.ten_rational_fail"]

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
    assert len(set(wants)) == len(wants) == 103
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
    assert ls == set(GENERAL), ls ^ set(GENERAL)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_general_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder=ROOT
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalGeneralCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==GENERALAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalGeneralCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalGeneralCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
