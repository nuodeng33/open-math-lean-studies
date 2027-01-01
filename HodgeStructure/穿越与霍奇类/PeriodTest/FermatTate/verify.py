"""Proof replay for the largest labels allowed by the six-entry Fermat projection criteria.
Use only pinned libraries and the local proofs plus their audit module.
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
MODULES=["FermatTateSign","FermatTateAnchor","FermatTateBox","FermatTateSignal","FermatTatePeak","FermatTateCaps","FermatTateFive","FermatTateTensor","FermatTateOrient","FermatTateSeven","FermatTateProfile","FermatTateLarge","FermatTateSupport","FermatTateThirteen","FermatTateModel","FermatTateAudit"]
AUDITED=["FermatTate.Sign","FermatTate.Sign.mul","FermatTate.Sign.sq","FermatTate.Sign.cancel","FermatTate.row_seven","FermatTate.row_five","FermatTate.Box","FermatTate.same_flip","FermatTate.sign_grid","FermatTate.sum_sign","FermatTate.sign_endpoint","FermatTate.anchor_signs","FermatTate.norm_at_anchor","FermatTate.tray","FermatTate.cell","FermatTate.Rectangles","FermatTate.column","FermatTate.cell_differences","FermatTate.square_separation","FermatTate.grid_bijective","FermatTate.grid_entry","FermatTate.four_twenty","FermatTate.Integral","FermatTate.Integral.unit","FermatTate.Detect","FermatTate.Detect.unit","FermatTate.Rows","FermatTate.Paired","FermatTate.row_gap","FermatTate.pair_floor","FermatTate.rows_min","FermatTate.paired_bound","FermatTate.paired_two","FermatTate.paired_six","FermatTate.Bounded","FermatTate.six_bounds","FermatTate.six_peak","FermatTate.double5","FermatTate.negate5","FermatTate.delta5","FermatTate.diff5","FermatTate.transfer5","FermatTate.transfer5_bounded","FermatTate.transfer5_faithful","FermatTate.six_by_five","FermatTate.Weight","FermatTate.six_upper","FermatTate.cap_attained","FermatTate.one_defect","FermatTate.forced_half","FermatTate.AtTwentyThree","FermatTate.exclude_twenty_three","FermatTate.triple5","FermatTate.triple5_constant","FermatTate.Drop5","FermatTate.AtThirteen","FermatTate.exclude_thirteen","FermatTate.cut","FermatTate.prodTest","FermatTate.Probe","FermatTate.prod_bound","FermatTate.probe_pair","FermatTate.cut_replace","FermatTate.six_mask","FermatTate.all_digits","FermatTate.aligned_five","FermatTate.two_digits","FermatTate.Oriented","FermatTate.no_oriented","FermatTate.norm_at_box","FermatTate.BoxObstruction","FermatTate.exclude_seven","FermatTate.cap","FermatTate.Tall","FermatTate.Locus","FermatTate.Profile","FermatTate.cap_decreases","FermatTate.locus_two","FermatTate.locus_six","FermatTate.no_triple_at_seven","FermatTate.Name","FermatTate.small_name","FermatTate.upper_four","FermatTate.no_seven_at_large","FermatTate.no_four_five","FermatTate.at_least_seventeen","FermatTate.at_thirteen","FermatTate.at_twenty_three","FermatTate.Funnel","FermatTate.big_prime","FermatTate.large_profile","FermatTate.Labels","FermatTate.thirteen","FermatTate.Watch","FermatTate.Triangular","FermatTate.Boundary","FermatTate.Apex","FermatTate.apex_exists","FermatTate.apex_profile","FermatTate.funnel_card","FermatTate.funnel_pair","FermatTate.small_pair","FermatTate.SixWordSupport","FermatTate.apex_large","FermatTate.apex_small","FermatTate.thirteen_support","FermatTate.signal_one","FermatTate.model_small","FermatTate.four_rows","FermatTate.model_five","FermatTate.Admissible","FermatTate.diagonal","FermatTate.diagonal_tri","FermatTate.model_pair","FermatTate.codes","FermatTate.profile_codes"]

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
    assert len(set(wants)) == len(wants) == 115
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
    with tempfile.TemporaryDirectory(prefix='fermattate_') as tmp:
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
            if name=='FermatTateAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh FermatTateAudit',flush=True)
        print(run([checker,'--verbose','--fresh','FermatTateAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
