"""Rebuild and replay the Laurent band and nodal correspondence certificate."""
from pathlib import Path
from hashlib import sha256
import sys, subprocess, os, re, tempfile

if not __debug__:
    raise SystemExit("Do not use Python -O.")
import argparse
PINS={"mathlib":"58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf","plausible":"a8bf4891aaf66ddc65658bd750547a9bf92d24e9","LeanSearchClient":"bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c","importGraph":"f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4","proofwidgets":"b73b2425e20b658d63cd5ae2ed30be6348834470","aesop":"ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2","Qq":"18f91fdfbd847b5caa9f53cab0431d61a070bb7e","batteries":"18769424d1fbdc9c879be31a1c59d2f3aa5622b1","Cli":"34f029c3662d55f9d83b8231c636030769aaa555"}
by_pass=re.compile(rb'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|ofReduceBool|ofReduceNat|sorryAx|run_cmd|run_tac)\b')
ROOT=Path(__file__).resolve().parent
FLAGS=['--trust=0','-j1','-M','3200','-DwarningAsError=true']
ALLOWED={'propext','Classical.choice','Quot.sound'}
MODULES=["RibbonBand","RibbonEnds","RibbonCore","RibbonSplit","RibbonModel","RibbonPair","RibbonLinear","RibbonAll","RibbonScalars","RibbonGlue","RibbonProjector","RibbonFixed","RibbonResult","RibbonAudit"]
AUDITED=["KSRibbon.expand","KSRibbon.valid","KSRibbon.of_valid","KSRibbon.preserve_left","KSRibbon.act_left","KSRibbon.reverse","KSRibbon.b_first","KSRibbon.b_last","KSRibbon.b_ab","KSRibbon.orth","KSRibbon.x_b","KSRibbon.comm_x_a","KSRibbon.comm_x_b","KSRibbon.comm_x_c","KSRibbon.comm_x_y","KSRibbon.scalar_square","KSRibbon.curve","KSRibbon.corner","KSRibbon.defect_comm","KSRibbon.reverse_defect","KSRibbon.two_corners","KSRibbon.identity_row","KSRibbon.identity_left","KSRibbon.identity_right","KSRibbon.identity_upper","KSRibbon.identity_lower","KSRibbon.point_valid","KSRibbon.adjust","KSRibbon.rotate","KSRibbon.restore","KSRibbon.arm_mul","KSRibbon.square_sum","KSRibbon.drift","KSRibbon.geometry","KSRibbon.squeeze","KSRibbon.abstract_split","KSRibbon.delta_eq","KSRibbon.scale_eq","KSRibbon.center_eq","KSRibbon.upper_eq","KSRibbon.lower_eq","KSRibbon.positive_square","KSRibbon.forward","KSRibbon.to_two","KSRibbon.to_one","KSRibbon.split_equiv","KSRibbon.x_fixed","KSRibbon.y_fixed","KSRibbon.match_band","KSRibbon.certified_band","KSRibbon.product_low","KSRibbon.diagonal_top","KSRibbon.diagonal_bottom","KSRibbon.off_right","KSRibbon.off_left","KSRibbon.frame_sum","KSRibbon.lam_flip","KSRibbon.small_side","KSRibbon.other_side","KSRibbon.large_side","KSRibbon.phase_mul","KSRibbon.phase_add","KSRibbon.phase_one","KSRibbon.phase_act","KSRibbon.sat","KSRibbon.framing","KSRibbon.transition","KSRibbon.opposite","KSRibbon.phases","KSRibbon.opened","KSRibbon.phase_sub","KSRibbon.phase_smul","KSRibbon.phase_pow","KSRibbon.d₀_act","KSRibbon.d₁_act","KSRibbon.d₂_act","KSRibbon.read_source","KSRibbon.read_target","KSRibbon.coincide","KSRibbon.covector","KSRibbon.image","KSRibbon.regular","KSRibbon.clear_one","KSRibbon.clear_two","KSRibbon.local_charts"]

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
    body = (ROOT/'RIBBON-PATHS.txt').read_bytes()
    wants = re.findall(r'^  proofChain env \x60\x60([\w.]+) \x60\x60([\w.]+)$',body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 83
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
    with tempfile.TemporaryDirectory(prefix='ribbon_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            body=(ROOT/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='RibbonAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh RibbonAudit',flush=True)
        print(run([checker,'--verbose','--fresh','RibbonAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
