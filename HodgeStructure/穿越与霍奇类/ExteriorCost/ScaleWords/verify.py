"""Scale compression, highest weight elimination and even enveloping words.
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
MODULES=["SwBase","SwHigh","SwCut","SwRoot","SwExtract","SwTail","SwPair","SwRead","SwRec","SwResult","SwLocal","SwSand","SwJordan","SwSums","SwStep","SwEven","SwTransfer","SwGenerated","SwBridge","SwPoly","SwDelta","SwSample","SwSlope","SwPureSpan","SwIdentities","SwCorrect","SwPBW","SwSpans","SwBilinear","SwMirror","SwParity","SwAll","SwExact","SwAudit"]
AUDITED=["ScaleWords.ad","ScaleWords.ad_apply","ScaleWords.ad_mul","ScaleWords.Pure","ScaleWords.High","ScaleWords.pure_mul","ScaleWords.high_left","ScaleWords.lower","ScaleWords.high_mul","ScaleWords.Filtered","ScaleWords.filters_comm","ScaleWords.filters_mul","ScaleWords.filters_one","ScaleWords.cut","ScaleWords.cut_apply","ScaleWords.pure_kill","ScaleWords.cut_filters","ScaleWords.kill_high","ScaleWords.lift_low","ScaleWords.Tail","ScaleWords.tail_power","ScaleWords.tail_high","ScaleWords.high_neg","ScaleWords.first","ScaleWords.top","ScaleWords.extra","ScaleWords.down","ScaleWords.up","ScaleWords.enters","ScaleWords.returns","ScaleWords.down_apply","ScaleWords.up_apply","ScaleWords.twice","ScaleWords.read_tail","ScaleWords.read_square","ScaleWords.read_high","ScaleWords.edge","ScaleWords.Meeting","ScaleWords.meet_init","ScaleWords.meet_step","ScaleWords.product_read","ScaleWords.Bracket","ScaleWords.vanish","ScaleWords.wedge","ScaleWords.expand","ScaleWords.turn","ScaleWords.jordan","ScaleWords.equal_halves","ScaleWords.seed","ScaleWords.SquareSpan","ScaleWords.use_squares","ScaleWords.close_one","ScaleWords.Rules","ScaleWords.flip","ScaleWords.plus","ScaleWords.even_left","ScaleWords.pair","ScaleWords.Along","ScaleWords.transfer_ad","ScaleWords.collides","ScaleWords.FromMarks","ScaleWords.generated","ScaleWords.Deck","ScaleWords.rules","ScaleWords.all_even","ScaleWords.Poly","ScaleWords.poly_const","ScaleWords.poly_add","ScaleWords.poly_map","ScaleWords.poly_more","ScaleWords.poly_next","ScaleWords.poly_all","ScaleWords.slope","ScaleWords.slope_diff","ScaleWords.slope_poly","ScaleWords.powers","ScaleWords.in_power","ScaleWords.powers_mono","ScaleWords.slope_in","ScaleWords.poly_zero","ScaleWords.swap_power","ScaleWords.correction","ScaleWords.Lie","ScaleWords.Advances","ScaleWords.Correct","ScaleWords.start_correct","ScaleWords.grow","ScaleWords.pivot","ScaleWords.stage","ScaleWords.correct","ScaleWords.advance","ScaleWords.Via","ScaleWords.pbw","ScaleWords.orbit","ScaleWords.pairs","ScaleWords.Mirror","ScaleWords.pal","ScaleWords.straight","ScaleWords.reflected","ScaleWords.signs","ScaleWords.double_read","ScaleWords.read_words","ScaleWords.symmetric","ScaleWords.separate"]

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
    assert len(set(wants)) == len(wants) == 93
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
    with tempfile.TemporaryDirectory(prefix='scalewords_') as tmp:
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
            if name=='SwAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (base and local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Additional module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh SwAudit',flush=True)
        print(run([checker,'--verbose','--fresh','SwAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
