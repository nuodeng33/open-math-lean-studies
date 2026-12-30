"""Cyclic covers of 2-power order. All levels, integral quotients and Fermat words."""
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
DYADIC=["KSFinalDyTaylor","KSFinalDyErase","KSFinalDyTree","KSFinalDyThree","KSFinalDyUniversal","KSFinalDyLevels","KSFinalDyEndpoint","KSFinalDyBranches","KSFinalDyEight","KSFinalDyFirst","KSFinalDyFour","KSFinalDyAlphabet","KSFinalDyAssembly","KSFinalDyNormal","KSFinalDyFlat","KSFinalDySelf","KSFinalDyShift","KSFinalDyQuartet","KSFinalDyRadix","KSFinalDyAnti","KSFinalDyFold","KSFinalDyInject","KSFinalDyCyclic","KSFinalDyScan","KSFinalDySpectrum","KSFinalDyEnumeration","KSFinalDyAngle","KSFinalDyBound","KSFinalDyHodge","KSFinalDyadicCheck"]
FOLDERS={"ChordOrder":"Chord","ChordDigit":"Chord","ChordCentre":"Chord","ChordShift":"Chord","ChordWord":"Chord","ChordErase":"Chord","ChordRead":"Chord","KSFinalDyTaylor":"Dyadic","KSFinalDyErase":"Dyadic","KSFinalDyTree":"Dyadic","KSFinalDyThree":"Dyadic","KSFinalDyUniversal":"Dyadic","KSFinalDyLevels":"Dyadic","KSFinalDyEndpoint":"Dyadic","KSFinalDyBranches":"Dyadic","KSFinalDyEight":"Dyadic","KSFinalDyFirst":"Dyadic","KSFinalDyFour":"Dyadic","KSFinalDyAlphabet":"Dyadic","KSFinalDyAssembly":"Dyadic","KSFinalDyNormal":"Dyadic","KSFinalDyFlat":"Dyadic","KSFinalDySelf":"Dyadic","KSFinalDyShift":"Dyadic","KSFinalDyQuartet":"Dyadic","KSFinalDyRadix":"Dyadic","KSFinalDyAnti":"Dyadic","KSFinalDyFold":"Dyadic","KSFinalDyInject":"Dyadic","KSFinalDyCyclic":"Dyadic","KSFinalDyScan":"Dyadic","KSFinalDySpectrum":"Dyadic","KSFinalDyEnumeration":"Dyadic","KSFinalDyAngle":"Dyadic","KSFinalDyBound":"Dyadic","KSFinalDyHodge":"Dyadic","KSFinalDyadicCheck":"Dyadic"}
MODULES=list(FOLDERS)
CHECKS={}
DYADICAUDIT=["KSFinal.Dyadic.jet_zero","KSFinal.Dyadic.center","KSFinal.Dyadic.jet","KSFinal.Dyadic.centre_read","KSFinal.Dyadic.familyScore","KSFinal.Dyadic.original","KSFinal.Dyadic.translated","KSFinal.Dyadic.sync","KSFinal.Dyadic.forward","KSFinal.Dyadic.back","KSFinal.Dyadic.forward_back","KSFinal.Dyadic.transfer","KSFinal.Dyadic.transport_zero","KSFinal.Dyadic.erase_score_zero","KSFinal.Dyadic.erase_back","KSFinal.Dyadic.vanish_split","KSFinal.Dyadic.Tree","KSFinal.Dyadic.charge","KSFinal.Dyadic.gather","KSFinal.Dyadic.gather_eval","KSFinal.Dyadic.legal","KSFinal.Dyadic.proper","KSFinal.Dyadic.available","KSFinal.Dyadic.screenAt","KSFinal.Dyadic.proper_read","KSFinal.Dyadic.available_le","KSFinal.Dyadic.family_sub","KSFinal.Dyadic.legal_sub","KSFinal.Dyadic.flat_legal","KSFinal.Dyadic.plant","KSFinal.Dyadic.place","KSFinal.Dyadic.graft","KSFinal.Dyadic.plant_zero","KSFinal.Dyadic.charge_plant","KSFinal.Dyadic.gather_place","KSFinal.Dyadic.gather_graft","KSFinal.Dyadic.three_tree","KSFinal.Dyadic.screen_iff","KSFinal.Dyadic.classes","KSFinal.Dyadic.represent","KSFinal.Dyadic.separate","KSFinal.Dyadic.plus","KSFinal.Dyadic.minus","KSFinal.Dyadic.Level","KSFinal.Dyadic.weight","KSFinal.Dyadic.modulus","KSFinal.Dyadic.upper","KSFinal.Dyadic.top_weight","KSFinal.Dyadic.weight_mod","KSFinal.Dyadic.weight_eval","KSFinal.Dyadic.value","KSFinal.Dyadic.digit_formula","KSFinal.Dyadic.same","KSFinal.Dyadic.gather_dvd","KSFinal.Dyadic.same_legal","KSFinal.Dyadic.same_value","KSFinal.Dyadic.admitted","KSFinal.Dyadic.subdata","KSFinal.Dyadic.assembled","KSFinal.Dyadic.divides","KSFinal.Dyadic.all_layers","KSFinal.Dyadic.three_layers","KSFinal.Dyadic.quotient","KSFinal.Dyadic.representatives","KSFinal.Dyadic.lift_independent","KSFinal.Dyadic.block","KSFinal.Dyadic.block_val","KSFinal.Dyadic.block_visible","KSFinal.Dyadic.top_missing","KSFinal.Dyadic.self_dual_free","KSFinal.Dyadic.Eight.Table","KSFinal.Dyadic.Eight.branches","KSFinal.Dyadic.Eight.residue","KSFinal.Dyadic.Eight.weight8","KSFinal.Dyadic.Eight.input","KSFinal.Dyadic.Eight.primitive","KSFinal.Dyadic.Eight.physical","KSFinal.Dyadic.Eight.U","KSFinal.Dyadic.Eight.V","KSFinal.Dyadic.Eight.valid","KSFinal.Dyadic.Eight.conditions","KSFinal.Dyadic.Eight.missing","KSFinal.Dyadic.Eight.generated","KSFinal.Dyadic.Eight.parity","KSFinal.Dyadic.Eight.missing_even","KSFinal.Dyadic.Eight.readZero","KSFinal.Dyadic.Eight.all_even","KSFinal.Dyadic.Eight.block01","KSFinal.Dyadic.Eight.coordinates","KSFinal.Dyadic.Eight.erase_two","KSFinal.Dyadic.Eight.exact_eight","KSFinal.Dyadic.Eight.bounded","KSFinal.Dyadic.Eight.degree","KSFinal.Dyadic.Eight.omitted","KSFinal.Dyadic.Eight.each_odd","KSFinal.Dyadic.Eight.omitted_degree","KSFinal.Dyadic.Eight.first_bound","KSFinal.Dyadic.Eight.no_lower","KSFinal.Dyadic.Eight.signs","KSFinal.Dyadic.Eight.first_shared","KSFinal.Dyadic.Eight.column","KSFinal.Dyadic.Eight.character","KSFinal.Dyadic.Eight.four","KSFinal.Dyadic.Fermat.Letter","KSFinal.Dyadic.Fermat.live","KSFinal.Dyadic.Fermat.opposite","KSFinal.Dyadic.Fermat.involutive","KSFinal.Dyadic.Fermat.norm","KSFinal.Dyadic.Fermat.normal_weight","KSFinal.Dyadic.Fermat.norm_top","KSFinal.Dyadic.Fermat.norm_pull","KSFinal.Dyadic.Fermat.norm_split","KSFinal.Dyadic.Fermat.chargeP","KSFinal.Dyadic.Fermat.chargeB","KSFinal.Dyadic.Fermat.Ledger","KSFinal.Dyadic.Fermat.mark","KSFinal.Dyadic.Fermat.two_zero","KSFinal.Dyadic.Fermat.opp_mark","KSFinal.Dyadic.Fermat.Word","KSFinal.Dyadic.Fermat.atom","KSFinal.Dyadic.Fermat.pair","KSFinal.Dyadic.Fermat.split","KSFinal.Dyadic.Fermat.cell","KSFinal.Dyadic.Fermat.val","KSFinal.Dyadic.Fermat.val_add","KSFinal.Dyadic.Fermat.val_atom","KSFinal.Dyadic.Fermat.val_pair","KSFinal.Dyadic.Fermat.val_split","KSFinal.Dyadic.Fermat.val_cell","KSFinal.Dyadic.Fermat.Makes","KSFinal.Dyadic.Fermat.makes_zero","KSFinal.Dyadic.Fermat.pull","KSFinal.Dyadic.Fermat.atTop","KSFinal.Dyadic.Fermat.Flat","KSFinal.Dyadic.Fermat.Normalize","KSFinal.Dyadic.Fermat.Normalize.refl","KSFinal.Dyadic.Fermat.Normalize.atom","KSFinal.Dyadic.Fermat.Normalize.add","KSFinal.Dyadic.Fermat.normalize_node","KSFinal.Dyadic.Fermat.normalize","KSFinal.Dyadic.Fermat.val_cons","KSFinal.Dyadic.Fermat.bit_count","KSFinal.Dyadic.Fermat.coeff_count","KSFinal.Dyadic.Fermat.partner","KSFinal.Dyadic.Fermat.flat_makes","KSFinal.Dyadic.Fermat.exact_makes","KSFinal.Dyadic.Fermat.multiplier","KSFinal.Dyadic.Fermat.entry","KSFinal.Dyadic.Fermat.total","KSFinal.Dyadic.Fermat.bit_entry","KSFinal.Dyadic.Fermat.bit_total","KSFinal.Dyadic.Fermat.bit_vanish","KSFinal.Dyadic.Fermat.even_tuple","KSFinal.Dyadic.Fermat.lone_half","KSFinal.Dyadic.Fermat.five_power","KSFinal.Dyadic.Fermat.odd_unit","KSFinal.Dyadic.Fermat.two_order","KSFinal.Dyadic.Fermat.entry_not_zero","KSFinal.Dyadic.Fermat.parent_entry","KSFinal.Dyadic.Fermat.twin_entry","KSFinal.Dyadic.Fermat.rem","KSFinal.Dyadic.Fermat.half_sum","KSFinal.Dyadic.Fermat.residues","KSFinal.Dyadic.Fermat.quartet","KSFinal.Dyadic.Fermat.odd_expansion","KSFinal.Dyadic.Fermat.lower_entry","KSFinal.Dyadic.Fermat.covers","KSFinal.Dyadic.Weight.wave","KSFinal.Dyadic.Weight.wave_lt","KSFinal.Dyadic.Weight.wave_ne","KSFinal.Dyadic.Weight.irred","KSFinal.Dyadic.Weight.coprime","KSFinal.Dyadic.Weight.eval_wave","KSFinal.Dyadic.Weight.anti","KSFinal.Dyadic.Weight.w","KSFinal.Dyadic.Weight.carry","KSFinal.Dyadic.Weight.fold","KSFinal.Dyadic.Weight.total","KSFinal.Dyadic.Weight.total_val","KSFinal.Dyadic.Weight.total_move","KSFinal.Dyadic.Weight.total_split","KSFinal.Dyadic.Weight.negative","KSFinal.Dyadic.Weight.positive","KSFinal.Dyadic.Weight.faithful","KSFinal.Dyadic.Weight.shift","KSFinal.Dyadic.Weight.shift_at","KSFinal.Dyadic.Weight.repeated","KSFinal.Dyadic.Weight.sum_periodic","KSFinal.Dyadic.Weight.read","KSFinal.Dyadic.Weight.detect","KSFinal.Dyadic.Weight.scan","KSFinal.Dyadic.Weight.monomial_scan","KSFinal.Dyadic.Weight.shift_scan","KSFinal.Dyadic.Weight.scan_repeat","KSFinal.Dyadic.Weight.scan_zero","KSFinal.Dyadic.Weight.scan_reduce","KSFinal.Dyadic.Weight.scan_exact","KSFinal.Dyadic.Weight.scan_fold","KSFinal.Dyadic.Weight.double_norm","KSFinal.Dyadic.Weight.scan_layer","KSFinal.Dyadic.Weight.atLevel","KSFinal.Dyadic.Weight.rawScore","KSFinal.Dyadic.Weight.sum_layers","KSFinal.Dyadic.Weight.observed","KSFinal.Dyadic.Weight.observed_iff","KSFinal.Dyadic.Weight.complete","KSFinal.Dyadic.Fermat.Labels","KSFinal.Dyadic.Fermat.token","KSFinal.Dyadic.Fermat.tokens","KSFinal.Dyadic.Fermat.size_labels","KSFinal.Dyadic.Fermat.index","KSFinal.Dyadic.Fermat.exact_index","KSFinal.Dyadic.Fermat.signed_remainder","KSFinal.Dyadic.Fermat.half_rem","KSFinal.Dyadic.Fermat.five_odd","KSFinal.Dyadic.Fermat.angle_pos","KSFinal.Dyadic.Fermat.angle","KSFinal.Dyadic.Fermat.length_bound","KSFinal.Dyadic.Fermat.one_bound","KSFinal.Dyadic.Fermat.total_bound","KSFinal.Dyadic.Fermat.read_word","KSFinal.Dyadic.Fermat.zero_of_conjugates","KSFinal.Dyadic.Fermat.pair_read","KSFinal.Dyadic.Fermat.allSigns","KSFinal.Dyadic.Fermat.residues_add","KSFinal.Dyadic.Fermat.pair_signs","KSFinal.Dyadic.Fermat.made_signs","KSFinal.Dyadic.Fermat.criterion"]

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
    assert len(set(wants)) == len(wants) == 123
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
    ap.add_argument('--chord',type=Path,default=ROOT.parent.parent/'Chord')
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
    assert ls == set(DYADIC), ls ^ set(DYADIC)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_dyadic_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder=(args.chord if FOLDERS[name]=='Chord' else ROOT.parent/FOLDERS[name])
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalDyadicCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==DYADICAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalDyadicCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalDyadicCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
