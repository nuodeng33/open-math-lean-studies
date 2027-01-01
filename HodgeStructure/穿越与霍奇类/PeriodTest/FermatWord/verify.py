"""Proof replay for the fixed length denominator theorem for reduced Fermat characters.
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
MODULES=["FermatWordWeights","FermatWordJump","FermatWordLift","FermatWordCross","FermatWordHit","FermatWordLine","FermatWordRamanujan","FermatWordPhase","FermatWordWaves","FermatWordPeak","FermatWordChart","FermatWordUnits","FermatWordGain","FermatWordFreq","FermatWordTest","FermatWordValues","FermatWordDrop","FermatWordFinite","FermatWordUniform","FermatWordRelation","FermatWordAudit"]
AUDITED=["FermatWord.push","FermatWord.Distributed","FermatWord.Allowed","FermatWord.push_one","FermatWord.push_mul","FermatWord.push_sum","FermatWord.weight","FermatWord.recover","FermatWord.weight_zero","FermatWord.test","FermatWord.testDec","FermatWord.expand","FermatWord.Jumps","FermatWord.at_jump","FermatWord.distributed_jumps","FermatWord.primitive_lift","FermatWord.test_lift","FermatWord.jumps_in_level","FermatWord.slack","FermatWord.slack_pos","FermatWord.pair_cross","FermatWord.turn","FermatWord.cross","FermatWord.all_cross","FermatWord.place","FermatWord.orient","FermatWord.zero_divisor","FermatWord.hit","FermatWord.sum_line","FermatWord.Removable","FermatWord.place_fract","FermatWord.place_nz","FermatWord.ConstantAge","FermatWord.line_removes","FermatWord.mask","FermatWord.sum_at","FermatWord.ramanujan","FermatWord.totient_bound","FermatWord.character_push","FermatWord.phase","FermatWord.phase_add","FermatWord.phase_zero","FermatWord.phase_norm","FermatWord.phase_int","FermatWord.den_test","FermatWord.phase_period","FermatWord.phase_at","FermatWord.unit_push","FermatWord.phase_bound","FermatWord.phase_small","FermatWord.dot","FermatWord.dot_add","FermatWord.add_dot","FermatWord.dot_scale","FermatWord.Waves","FermatWord.atom","FermatWord.waves_const","FermatWord.Waves.add","FermatWord.Waves.mul","FermatWord.Waves.pow","FermatWord.waves_prod","FermatWord.amp","FermatWord.amp_range","FermatWord.amp_top","FermatWord.amp_expand","FermatWord.coord","FermatWord.peak","FermatWord.peak_poly","FermatWord.peak_cont","FermatWord.peak_range","FermatWord.peak_self","FermatWord.peak_top","FermatWord.age_closed","FermatWord.age_congr","FermatWord.peak_congr","FermatWord.peak_gap","FermatWord.ray","FermatWord.origin","FermatWord.chart","FermatWord.ray_add","FermatWord.ray_scale","FermatWord.chart_cont","FermatWord.drop_grid","FermatWord.cover","FermatWord.point","FermatWord.Balanced","FermatWord.mult","FermatWord.times","FermatWord.unit_mass","FermatWord.unit_integer","FermatWord.unit_chart","FermatWord.amplification","FermatWord.gain","FermatWord.high_side","FermatWord.common_den","FermatWord.obstacle","FermatWord.row","FermatWord.ray_row","FermatWord.chart_row","FermatWord.shifted","FermatWord.freq","FermatWord.freq_den","FermatWord.freq_dot","FermatWord.average","FermatWord.small_freq","FermatWord.mass","FermatWord.values","FermatWord.values_finite","FermatWord.point_bound","FermatWord.small_value","FermatWord.active","FermatWord.active_iff","FermatWord.active_row","FermatWord.cut","FermatWord.shift","FermatWord.drops","FermatWord.row_rewrite","FermatWord.along","FermatWord.cut_chart","FermatWord.chart_line","FermatWord.residue","FermatWord.violate","FermatWord.slice_finite","FermatWord.residue_finite","FermatWord.Clears","FermatWord.point_clear","FermatWord.clear_dvd","FermatWord.clear_family","FermatWord.clear_word","FermatWord.uniform","FermatWord.Raw","FermatWord.raw_balance","FermatWord.finite_denominator","FermatWord.Words","FermatWord.atomAt","FermatWord.generators","FermatWord.standard","FermatWord.Deleted","FermatWord.residueClass","FermatWord.zero_rule","FermatWord.full_order","FermatWord.residue_odd","FermatWord.residue_dist","FermatWord.deleted_of_removable","FermatWord.conductor","FermatWord.reduced_bound"]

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
    assert len(set(wants)) == len(wants) == 145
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
    with tempfile.TemporaryDirectory(prefix='fermatword_') as tmp:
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
            if name=='FermatWordAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh FermatWordAudit',flush=True)
        print(run([checker,'--verbose','--fresh','FermatWordAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
