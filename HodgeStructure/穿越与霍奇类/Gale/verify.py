"""Replay the circle integration and signed multiplicity theorems.

Use the toolchain and the prebuilt mathlib packages of ../Lean.
The replay does not touch any other checked-out sources.
"""
from pathlib import Path
from hashlib import sha256
import sys, subprocess, os, re, tempfile, argparse

MATH = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
def checked(cmd, dest, env):
    print('$',Path(cmd[0]).name,*map(str,cmd[1:]),flush=True)
    a=subprocess.run(cmd,cwd=dest,env=env,capture_output=True,encoding='utf8',errors='replace')
    print(a.stdout+a.stderr,flush=True,end='')
    if a.returncode!=0: raise SystemExit(a.returncode)
    return a.stdout

def build_one(f, b, dest, env, lean, hard=True):
    name=f[:-5]
    if re.search(rb'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_cmd|sorryAx)\b', b):
        raise ValueError(f)
    (dest/f).parent.mkdir(parents=True,exist_ok=True)
    (dest/f).write_bytes(b)
    print(name,sha256(b).hexdigest(),flush=True)
    return checked([str(lean),'-j1','--trust=0']+(['-DwarningAsError=true'] if hard else [])+['-o',name+'.olean',f],dest,env)

ROOT = Path(__file__).resolve().parent
MODULES = ["GaleLift","GaleMeasure","GaleBlock","GalePlane","GaleEnergy","GaleThree","GaleLimit","GaleJump","GaleTable","GaleCircle","GaleAudit"]
AXIOMS = {'propext','Classical.choice','Quot.sound'}
AUDITED = ["GaleCharge.center_meas","GaleCharge.coe_center","GaleCharge.center_bounds","GaleCharge.center_integral","GaleCharge.center_second","GaleCharge.center_min","GaleCharge.row_preserves","GaleCharge.change","GaleCharge.norm_center","GaleCharge.center_int","GaleCharge.center_quad","GaleCharge.ae_away","GaleCharge.gap_line","GaleCharge.Block.residue","GaleCharge.Block.meas","GaleCharge.Block.bdd","GaleCharge.Block.int","GaleCharge.Block.quad","GaleCharge.Block.mean","GaleCharge.Block.lower","GaleCharge.cont","GaleCharge.surj","GaleCharge.one_measure","GaleCharge.pair_surj","GaleCharge.pair_measure","GaleCharge.orthogonal","GaleCharge.diagonal","GaleCharge.energy","GaleCharge.sum_floor","GaleCharge.saturation","GaleCharge.forced","GaleCharge.three_directions","GaleCharge.pick","GaleCharge.correct","GaleCharge.one_side","GaleCharge.two_sides","GaleCharge.Block.near","GaleCharge.Block.from_ae","GaleCharge.jumps","GaleCharge.Block.total_eq","GaleCharge.Block.count_balance","GaleCharge.Block.after_cancel","GaleCharge.regular_ae","GaleCharge.reading_eq","GaleCharge.cancellation","GaleCharge.paired","GaleCharge.represents","GaleCharge.wall"]

def check_audit(txt):
    seen=set()
    for name,raw in re.findall(r"^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",txt,re.M):
        if name in seen: raise ValueError('Duplicate '+name)
        extra={a.strip() for a in raw.split(',') if a.strip()}-AXIOMS
        if extra: raise ValueError((name,extra))
        seen.add(name)
    if seen!=set(AUDITED):
        raise ValueError('Audit mismatch '+str(seen^set(AUDITED)))
    print('Axiom audit PASS:',len(seen),'declarations',flush=True)

def run():
    p=argparse.ArgumentParser()
    p.add_argument('--packages',type=Path,default=ROOT.parent/'Lean'/'.lake'/'packages')
    opt=p.parse_args()
    pkgs=opt.packages.resolve(strict=True)
    math=subprocess.check_output(['git','-C',str(pkgs/'mathlib'),'rev-parse','HEAD'],text=True).strip()
    if math!=MATH: raise ValueError(math)
    version=subprocess.check_output(['lean','--version'],cwd=ROOT,text=True).strip()
    if 'version 4.37.1,' not in version: raise ValueError(version)
    prefix=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ext='.exe' if sys.platform=='win32' else ''
    lean=prefix/'bin'/('lean'+ext)
    checker=prefix/'bin'/('leanchecker'+ext)
    print(version)
    print('mathlib',math)
    libs=[x/'.lake/build/lib/lean' for x in sorted(pkgs.iterdir())
          if (x/'.lake/build/lib/lean').is_dir()]
    if pkgs/'mathlib'/'.lake/build/lib/lean' not in libs: raise ValueError('No mathlib build found')
    with tempfile.TemporaryDirectory(prefix='gale_jump_') as folder:
        dest=Path(folder)
        env=os.environ.copy()
        env.update(LEAN_PATH=os.pathsep.join(map(str,[dest]+libs)),LEAN_NUM_THREADS='1')
        names=[]
        for module in MODULES:
            f=module+'.lean'
            txt=build_one(f,(ROOT/f).read_bytes(),dest,env,lean)
            if module=='GaleAudit':
                check_audit(txt)
            else:
                names.append(module)
        print('Clean build PASS',flush=True)
        for module in names:
            checked([checker,'--verbose',module],dest,env)
        checked([checker,'--verbose','--fresh','GaleAudit'],dest,env)
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':
    run()
