"""Clean-room kernel and axiom audit of the finite difference, incidence and signature tests."""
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
MODULES=["TraversalArithmetic.Dyadic","TraversalArithmetic.Residues","TraversalArithmetic.Unpaired","TraversalArithmetic.Additive","TraversalArithmetic.Units","TraversalArithmetic.Minor","TraversalArithmetic.Incidence","TraversalArithmetic.Gram","TraversalArithmetic.Bounds","TraversalArithmetic.Odd","TraversalArithmetic.Reduction","TraversalArithmetic.Weight","TraversalArithmetic.Height","TraversalArithmetic.Half","TraversalArithmetic.Binary","TraversalArithmetic.Examples","TraversalArithmetic.Audit"]
AUDITED=["TraversalArithmetic.Bit","TraversalArithmetic.bit_twice","TraversalArithmetic.bit_sum_zero","TraversalArithmetic.bit_mix","TraversalArithmetic.Independent","TraversalArithmetic.halve","TraversalArithmetic.shifted_independent","TraversalArithmetic.five_step","TraversalArithmetic.five_odd","TraversalArithmetic.FloorBits","TraversalArithmetic.floor_flip","TraversalArithmetic.powers_of_five","TraversalArithmetic.Modulus","TraversalArithmetic.modulus_eq","TraversalArithmetic.modulus_pos","TraversalArithmetic.Column","TraversalArithmetic.column_remainder","TraversalArithmetic.column_five","TraversalArithmetic.shifts_distinct","TraversalArithmetic.five_mod_four","TraversalArithmetic.five_modulus_mod_four","TraversalArithmetic.index","TraversalArithmetic.index_injective","TraversalArithmetic.represents","TraversalArithmetic.column_equal_canonical","TraversalArithmetic.quotients","TraversalArithmetic.column_neg","TraversalArithmetic.odd_rep","TraversalArithmetic.column_injective_unsigned","TraversalArithmetic.column_split","TraversalArithmetic.signed_columns","TraversalArithmetic.residue_independent","TraversalArithmetic.full_sum","TraversalArithmetic.toggle","TraversalArithmetic.toggle_sum","TraversalArithmetic.toggle_card","TraversalArithmetic.Apart","TraversalArithmetic.toggle_injective","TraversalArithmetic.negative","TraversalArithmetic.gain","TraversalArithmetic.smallest_gain","TraversalArithmetic.next_bit","TraversalArithmetic.unique_even_or_odd","TraversalArithmetic.power_constant","TraversalArithmetic.supportHit","TraversalArithmetic.difference","TraversalArithmetic.missing_sum","TraversalArithmetic.bit_balance","TraversalArithmetic.bit_affine","TraversalArithmetic.residue_filter","TraversalArithmetic.Repeated","TraversalArithmetic.partner","TraversalArithmetic.Digit","TraversalArithmetic.residue_step","TraversalArithmetic.unit_step","TraversalArithmetic.inverseLabel","TraversalArithmetic.repeated_units","TraversalArithmetic.inverse_apart","TraversalArithmetic.leftPick","TraversalArithmetic.rightPick","TraversalArithmetic.left_pick","TraversalArithmetic.right_pick","TraversalArithmetic.border","TraversalArithmetic.square_sound","TraversalArithmetic.minorExists","TraversalArithmetic.choose_minor","TraversalArithmetic.vanishes","TraversalArithmetic.minor_operator","TraversalArithmetic.rows","TraversalArithmetic.row_entry","TraversalArithmetic.rows_mul","TraversalArithmetic.no_lift","TraversalArithmetic.root_relation","TraversalArithmetic.annihilator","TraversalArithmetic.modulus_divides","TraversalArithmetic.signal_minor","TraversalArithmetic.norm_nonneg","TraversalArithmetic.norm_zero","TraversalArithmetic.reject","TraversalArithmetic.reject_orthogonal","TraversalArithmetic.reject_le","TraversalArithmetic.down","TraversalArithmetic.op","TraversalArithmetic.op_det","TraversalArithmetic.op_left","TraversalArithmetic.op_right","TraversalArithmetic.gram_entry","TraversalArithmetic.gram_blocks","TraversalArithmetic.op_value","TraversalArithmetic.gram_step","TraversalArithmetic.gram_bound","TraversalArithmetic.hadamard","TraversalArithmetic.Short","TraversalArithmetic.EvenRows","TraversalArithmetic.energy","TraversalArithmetic.bigRows","TraversalArithmetic.weighted_bound","TraversalArithmetic.sharp_product","TraversalArithmetic.big_odd","TraversalArithmetic.equal_mod_two","TraversalArithmetic.many_big","TraversalArithmetic.even_determinant","TraversalArithmetic.extra","TraversalArithmetic.many_twos","TraversalArithmetic.small_numbers","TraversalArithmetic.eight_bound","TraversalArithmetic.general_bound","TraversalArithmetic.rows_even","TraversalArithmetic.short_minor","TraversalArithmetic.even_minor","TraversalArithmetic.odd_sparse","TraversalArithmetic.odd_eight","TraversalArithmetic.digitJump","TraversalArithmetic.jump_perm","TraversalArithmetic.lift_one","TraversalArithmetic.sum_lifts","TraversalArithmetic.digitNat","TraversalArithmetic.bit_odd","TraversalArithmetic.reduce_digit","TraversalArithmetic.reduce_level","TraversalArithmetic.fill_nonunits","TraversalArithmetic.pow_odd","TraversalArithmetic.odd_power_end","TraversalArithmetic.normSum","TraversalArithmetic.reading","TraversalArithmetic.bit_lift","TraversalArithmetic.even4","TraversalArithmetic.norm_four","TraversalArithmetic.read_bound","TraversalArithmetic.norm_nonnegative","TraversalArithmetic.weighted_zero","TraversalArithmetic.odd_weighted_zero","TraversalArithmetic.add_norm","TraversalArithmetic.save_one","TraversalArithmetic.read_add","TraversalArithmetic.read_sub","TraversalArithmetic.recover_common","TraversalArithmetic.OddMask","TraversalArithmetic.bit_coefficient","TraversalArithmetic.mask_read","TraversalArithmetic.odd_mask_even","TraversalArithmetic.odd_mask_cost","TraversalArithmetic.oddSignal","TraversalArithmetic.odd_signal_odd","TraversalArithmetic.odd_signal_size","TraversalArithmetic.odd_signal_read","TraversalArithmetic.Input","TraversalArithmetic.odd_signal_constant","TraversalArithmetic.unsigned_odd","TraversalArithmetic.common_from_zero","TraversalArithmetic.baseOdd","TraversalArithmetic.base_lt","TraversalArithmetic.base_four","TraversalArithmetic.halfSize","TraversalArithmetic.halfSize_pos","TraversalArithmetic.size_eq","TraversalArithmetic.halfWave","TraversalArithmetic.half_residue","TraversalArithmetic.half_odd","TraversalArithmetic.half_bound","TraversalArithmetic.half_apart","TraversalArithmetic.residue_independent_fin","TraversalArithmetic.orbit","TraversalArithmetic.quotientWave","TraversalArithmetic.orbit_split","TraversalArithmetic.floor_identity","TraversalArithmetic.floor_read","TraversalArithmetic.even_coefficients","TraversalArithmetic.unsigned_binary","TraversalArithmetic.Quad","TraversalArithmetic.tableValue","TraversalArithmetic.Collision","TraversalArithmetic.boundary29","TraversalArithmetic.ramified_examples"]

def run(cmd, cwd, env):
    # Optional local guard before each compiler or kernel process on Windows.
    if os.name=='nt' and os.getenv('TRAVERSAL_ARITHMETIC_LOCAL_GUARD')=='1':
        from ctypes import Structure, WinDLL, c_uint32 as D, c_size_t as S, byref, sizeof, WinError, get_last_error
        class Info(Structure):
            _fields_=[('cb',D),('commit',S),('limit',S),('peak',S),('total',S),('free',S),('cache',S),('ktot',S),('kp',S),('knp',S),('page',S),('h',D),('p',D),('t',D)]
        ps=WinDLL('psapi',use_last_error=True)
        mem=Info()
        if not ps.GetPerformanceInfo(byref(mem),sizeof(mem)):
            raise WinError(get_last_error())
        ram=mem.free*mem.page
        avail=(mem.limit-mem.commit)*mem.page
        if ram<=5*2**30 or avail<8*2**30:
            print('GATED')
            raise SystemExit(7)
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
    assert len(set(wants)) == len(wants) == 41
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = run([lean,*FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,required=True)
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
    assert 'commit 6be762c4573d467cf3159beda61a8e74cc269a36' in version
    assert (ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.1'
    print(version)
    with tempfile.TemporaryDirectory(prefix='tari_',dir=ROOT) as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        source_decls=[]
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            body=(ROOT/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            if name!='TraversalArithmetic.Audit':
                source_decls.extend('TraversalArithmetic.'+x for x in re.findall(r'^(?:@\[simp\] )?(?:noncomputable )?(?:theorem|def|abbrev|inductive) ([_A-Za-z0-9]+)',body.decode(),re.M))
            else:
                assert source_decls == AUDITED
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='TraversalArithmetic.Audit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose','TraversalArithmetic'],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh TraversalArithmetic.Audit',flush=True)
        print(run([checker,'--verbose','--fresh','TraversalArithmetic.Audit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
