"""Replay the K3 matrix compatibility bridge with pinned monograph sources.

Use a complete clone of nuodeng33/open-math-lean-studies with the pinned commit
available. The toolchain and the prebuilt mathlib packages are those of ../Lean.
This script does not fetch dependencies or change any checked-out source.
"""
from pathlib import Path
from hashlib import sha256
import sys, subprocess, os, re, tempfile, argparse

REV = 'fe18309ba63388af480aa1ebd3190139ce9bdd05'
MATH = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
UPSTREAM = ["Basic","MenuError","FiniteCover","OpenLocus","Components","Presentation","StableCore/Glaeser","NormRobustness","StableCore/CoreEquivalence"]
PREFIX = 'StructureCompetition/Lean/'
def pinned(repo):
    for module in UPSTREAM:
        f = 'StructureCompetition/' + module + '.lean'
        b = subprocess.check_output(['git','-C',str(repo),'show',REV+':'+PREFIX+f])
        yield f, b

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
MODULES = ["PairProduct","PairSpace","PairScore","PairChoices","PairPath","AllPairs","PairAudit"]
AXIOMS = {'propext','Classical.choice','Quot.sound'}
AUDITED = ["PairExtension.idempotent_factor","PairExtension.zero_product_factor","PairExtension.sharp_factor","PairExtension.output_cont","PairExtension.mark_cont","PairExtension.legal","PairExtension.nearby","PairExtension.level_cont","PairExtension.rank_pair","PairExtension.range_retraction","PairExtension.sq_proj","PairExtension.dim_proj","PairExtension.level_forced","PairExtension.gram_cont","PairExtension.lift_cont","PairExtension.gram_lift","PairExtension.lift_valid","PairExtension.lift_recovers","PairExtension.open_good","PairExtension.robust_good","PairExtension.selected","PairExtension.exact_image","PairExtension.subspace_at","PairExtension.finite_score","PairExtension.dim_spaces","PairExtension.p_dist","PairExtension.component_price","PairExtension.stable_price","PairExtension.robust_price","PairExtension.target_compact","PairExtension.target_nonempty","PairExtension.adaptive_zero","PairExtension.simultaneous","PairExtension.independent","PairExtension.rectangle","PairExtension.classify","PairExtension.same_future","PairExtension.contracts","PairExtension.after_forgetting","PairExtension.penc_zero","PairExtension.penc_one","PairExtension.reg_conn","PairExtension.proj_pair","PairExtension.change_frame","PairExtension.gram_unit","PairExtension.twist_idem","PairExtension.move_unit","PairExtension.walk_cont","PairExtension.end_walk","PairExtension.same_walk","PairExtension.test_nonempty","PairExtension.compact_all","PairExtension.value_mono","PairExtension.covers_same_dim","PairExtension.all_upper","PairExtension.all_values","PairExtension.all_zero","PairExtension.all_simultaneous","StructureCompetition.theorem1_simultaneous_minimum","StructureCompetition.coarsening_id_single_strategy"]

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
    p.add_argument('--repo',type=Path,default=ROOT.parents[2],
                   help='local checkout containing the pinned monograph revision')
    p.add_argument('--packages',type=Path,default=ROOT.parent/'Lean'/'.lake'/'packages')
    opt=p.parse_args()
    pkgs=opt.packages.resolve(strict=True)
    repo=opt.repo.resolve(strict=True)
    math=subprocess.check_output(['git','-C',str(pkgs/'mathlib'),'rev-parse','HEAD'],text=True).strip()
    if math!=MATH: raise ValueError(math)
    version=subprocess.check_output(['lean','--version'],cwd=ROOT,text=True).strip()
    if 'version 4.37.1,' not in version: raise ValueError(version)
    prefix=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ext='.exe' if sys.platform=='win32' else ''
    lean=prefix/'bin'/('lean'+ext)
    checker=prefix/'bin'/('leanchecker'+ext)
    print(version,'\nmathlib',math,'\nmonograph',REV)
    libs=[x/'.lake/build/lib/lean' for x in sorted(pkgs.iterdir())
          if (x/'.lake/build/lib/lean').is_dir()]
    if pkgs/'mathlib'/'.lake/build/lib/lean' not in libs: raise ValueError('No mathlib build found')
    with tempfile.TemporaryDirectory(prefix='ext_pairs_') as folder:
        dest=Path(folder)
        env=os.environ.copy()
        env.update(LEAN_PATH=os.pathsep.join(map(str,[dest]+libs)),LEAN_NUM_THREADS='1')
        names=[]
        for f,b in pinned(repo):
            build_one(f,b,dest,env,lean)
            names.append(f[:-5].replace('/','.'))
        for module in MODULES:
            f=module+'.lean'
            txt=build_one(f,(ROOT/f).read_bytes(),dest,env,lean)
            if module=='PairAudit':
                check_audit(txt)
            else:
                names.append(module)
        print('Clean build PASS',flush=True)
        for module in names:
            checked([checker,'--verbose',module],dest,env)
        checked([checker,'--verbose','--fresh','PairAudit'],dest,env)
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':
    run()
