"""Fourth order derivatives and degree twenty-four span for a four-end pencil.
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
MODULES=["QuadRows","QuadStep","QuadPoly","QuadBlock0","QuadBlock1","QuadBlock2","QuadBlock3","QuadBlock4","QuadZero","QuadSpan","QuadJet","QuadAudit"]
AUDITED=["FourEnds.scale_pos","FourEnds.left","FourEnds.right","FourEnds.left_eq","FourEnds.right_eq","FourEnds.pure_left","FourEnds.pure_right","FourEnds.step","FourEnds.exhausted","FourEnds.formula","FourEnds.Block0.r8_2","FourEnds.Block0.r7_3","FourEnds.Block0.r12_3","FourEnds.Block0.r6_4","FourEnds.Block0.r11_4","FourEnds.Block0.r16_4","FourEnds.Block0.r0_5","FourEnds.Block0.r5_5","FourEnds.Block0.r10_5","FourEnds.Block0.r4_6","FourEnds.Block0.r9_6","FourEnds.Block0.r14_6","FourEnds.Block0.r3_7","FourEnds.Block0.r8_7","FourEnds.Block0.r2_8","FourEnds.Block0.r7_8","FourEnds.Block0.r12_8","FourEnds.Block0.r1_9","FourEnds.Block0.r6_9","FourEnds.Block0.r0_10","FourEnds.Block0.r5_10","FourEnds.Block0.r10_10","FourEnds.Block0.r4_11","FourEnds.Block0.r3_12","FourEnds.Block0.r8_12","FourEnds.Block0.test0","FourEnds.Block0.r15_5","FourEnds.Block0.r13_7","FourEnds.Block0.r11_9","FourEnds.Block0.r9_11","FourEnds.Block0.r2_13","FourEnds.Block0.r7_13","FourEnds.Block0.test1","FourEnds.Block0.r1_14","FourEnds.Block0.r6_14","FourEnds.Block0.test2","FourEnds.Block0.r0_15","FourEnds.Block0.r5_15","FourEnds.Block0.test3","FourEnds.Block0.r4_16","FourEnds.Block0.test4","FourEnds.Block0.base0","FourEnds.Block0.base1","FourEnds.Block0.base2","FourEnds.Block0.base3","FourEnds.Block0.base4","FourEnds.Block1.r8_3","FourEnds.Block1.r7_4","FourEnds.Block1.r12_4","FourEnds.Block1.r1_5","FourEnds.Block1.r6_5","FourEnds.Block1.r0_6","FourEnds.Block1.r5_6","FourEnds.Block1.r10_6","FourEnds.Block1.r4_7","FourEnds.Block1.r3_8","FourEnds.Block1.r8_8","FourEnds.Block1.r2_9","FourEnds.Block1.r1_10","FourEnds.Block1.r6_10","FourEnds.Block1.r4_12","FourEnds.Block1.test0","FourEnds.Block1.r5_1","FourEnds.Block1.r9_2","FourEnds.Block1.r13_3","FourEnds.Block1.r17_4","FourEnds.Block1.r11_5","FourEnds.Block1.r15_6","FourEnds.Block1.r9_7","FourEnds.Block1.r13_8","FourEnds.Block1.r7_9","FourEnds.Block1.r11_10","FourEnds.Block1.r0_11","FourEnds.Block1.r5_11","FourEnds.Block1.r9_12","FourEnds.Block1.test1","FourEnds.Block1.r16_5","FourEnds.Block1.r14_7","FourEnds.Block1.r12_9","FourEnds.Block1.r10_11","FourEnds.Block1.r3_13","FourEnds.Block1.r8_13","FourEnds.Block1.test2","FourEnds.Block1.r2_14","FourEnds.Block1.r7_14","FourEnds.Block1.test3","FourEnds.Block1.r1_15","FourEnds.Block1.r6_15","FourEnds.Block1.test4","FourEnds.Block1.base0","FourEnds.Block1.base1","FourEnds.Block1.base2","FourEnds.Block1.base3","FourEnds.Block1.base4","FourEnds.Block2.r5_2","FourEnds.Block2.r9_3","FourEnds.Block2.r8_4","FourEnds.Block2.r13_4","FourEnds.Block2.r2_5","FourEnds.Block2.r7_5","FourEnds.Block2.r1_6","FourEnds.Block2.r6_6","FourEnds.Block2.r11_6","FourEnds.Block2.r0_7","FourEnds.Block2.r5_7","FourEnds.Block2.r4_8","FourEnds.Block2.r9_8","FourEnds.Block2.r3_9","FourEnds.Block2.r2_10","FourEnds.Block2.r7_10","FourEnds.Block2.r1_11","FourEnds.Block2.r0_12","FourEnds.Block2.r5_12","FourEnds.Block2.test0","FourEnds.Block2.r12_5","FourEnds.Block2.r10_7","FourEnds.Block2.r8_9","FourEnds.Block2.r6_11","FourEnds.Block2.r4_13","FourEnds.Block2.test1","FourEnds.Block2.r6_1","FourEnds.Block2.r10_2","FourEnds.Block2.r14_3","FourEnds.Block2.r18_4","FourEnds.Block2.r16_6","FourEnds.Block2.r14_8","FourEnds.Block2.r12_10","FourEnds.Block2.r10_12","FourEnds.Block2.test2","FourEnds.Block2.r17_5","FourEnds.Block2.r15_7","FourEnds.Block2.r13_9","FourEnds.Block2.r11_11","FourEnds.Block2.r9_13","FourEnds.Block2.test3","FourEnds.Block2.r3_14","FourEnds.Block2.r8_14","FourEnds.Block2.test4","FourEnds.Block2.base0","FourEnds.Block2.base1","FourEnds.Block2.base2","FourEnds.Block2.base3","FourEnds.Block2.base4","FourEnds.Block3.r6_2","FourEnds.Block3.r5_3","FourEnds.Block3.r10_3","FourEnds.Block3.r9_4","FourEnds.Block3.r14_4","FourEnds.Block3.r3_5","FourEnds.Block3.r8_5","FourEnds.Block3.r2_6","FourEnds.Block3.r7_6","FourEnds.Block3.r12_6","FourEnds.Block3.r1_7","FourEnds.Block3.r6_7","FourEnds.Block3.r0_8","FourEnds.Block3.r5_8","FourEnds.Block3.r10_8","FourEnds.Block3.r4_9","FourEnds.Block3.r3_10","FourEnds.Block3.r8_10","FourEnds.Block3.r2_11","FourEnds.Block3.r1_12","FourEnds.Block3.r6_12","FourEnds.Block3.test0","FourEnds.Block3.r13_5","FourEnds.Block3.r11_7","FourEnds.Block3.r9_9","FourEnds.Block3.r7_11","FourEnds.Block3.r0_13","FourEnds.Block3.r5_13","FourEnds.Block3.test1","FourEnds.Block3.r4_14","FourEnds.Block3.test2","FourEnds.Block3.r7_1","FourEnds.Block3.r11_2","FourEnds.Block3.r15_3","FourEnds.Block3.r19_4","FourEnds.Block3.r17_6","FourEnds.Block3.r15_8","FourEnds.Block3.r13_10","FourEnds.Block3.r11_12","FourEnds.Block3.test3","FourEnds.Block3.r18_5","FourEnds.Block3.r16_7","FourEnds.Block3.r14_9","FourEnds.Block3.r12_11","FourEnds.Block3.r10_13","FourEnds.Block3.test4","FourEnds.Block3.base0","FourEnds.Block3.base1","FourEnds.Block3.base2","FourEnds.Block3.base3","FourEnds.Block3.base4","FourEnds.Block4.r7_2","FourEnds.Block4.r6_3","FourEnds.Block4.r11_3","FourEnds.Block4.r5_4","FourEnds.Block4.r10_4","FourEnds.Block4.r15_4","FourEnds.Block4.r4_5","FourEnds.Block4.r9_5","FourEnds.Block4.r3_6","FourEnds.Block4.r8_6","FourEnds.Block4.r13_6","FourEnds.Block4.r2_7","FourEnds.Block4.r7_7","FourEnds.Block4.r1_8","FourEnds.Block4.r6_8","FourEnds.Block4.r11_8","FourEnds.Block4.r0_9","FourEnds.Block4.r5_9","FourEnds.Block4.r4_10","FourEnds.Block4.r9_10","FourEnds.Block4.r3_11","FourEnds.Block4.r2_12","FourEnds.Block4.r7_12","FourEnds.Block4.test0","FourEnds.Block4.r14_5","FourEnds.Block4.r12_7","FourEnds.Block4.r10_9","FourEnds.Block4.r8_11","FourEnds.Block4.r1_13","FourEnds.Block4.r6_13","FourEnds.Block4.test1","FourEnds.Block4.r0_14","FourEnds.Block4.r5_14","FourEnds.Block4.test2","FourEnds.Block4.r4_15","FourEnds.Block4.test3","FourEnds.Block4.r8_1","FourEnds.Block4.r12_2","FourEnds.Block4.r16_3","FourEnds.Block4.r20_4","FourEnds.Block4.r18_6","FourEnds.Block4.r16_8","FourEnds.Block4.r14_10","FourEnds.Block4.r12_12","FourEnds.Block4.test4","FourEnds.Block4.base0","FourEnds.Block4.base1","FourEnds.Block4.base2","FourEnds.Block4.base3","FourEnds.Block4.base4","FourEnds.small","FourEnds.all_zero","FourEnds.form_eq","FourEnds.basic","FourEnds.fourth","FourEnds.quotient_rows","FourEnds.swap_word","FourEnds.vanish","FourEnds.degree_twenty_four","FourEnds.direction_eq","FourEnds.split_one","FourEnds.product_form","FourEnds.contains","FourEnds.mixed_degree","FourEnds.jet_kernel"]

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
    assert len(set(wants)) == len(wants) == 73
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
    with tempfile.TemporaryDirectory(prefix='quad_') as tmp:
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
            if name=='QuadAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh QuadAudit',flush=True)
        print(run([checker,'--verbose','--fresh','QuadAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
