"""Exact polynomial degree for genuine Clifford four-form measurements."""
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
BASE=["KSFinalExterior","KSFinalScale","KSFinalPeriod","KSFinalParity","KSFinalSpin","KSFinalObserve","KSFinalWords","KSFinalFormula","KSFinalDimension","KSFinalSeparation","KSFinalFrame","KSFinalAssemble","KSFinalDecode","KSFinalEncode","KSFinalProjection","KSFinalRetraction","KSFinalTensor","KSFinalComponents","KSFinalPowers","KSFinalTransfer","KSFinalBands","KSFinalFamily","KSFinalSigns","KSFinalCentralizer","KSFinalTrace","KSFinalExtract","KSFinalNorm","KSFinalThirtyTwo","KSFinalCheck"]
EXTRA=["KSFinalRigidity","KSFinalOdd","KSFinalGram","KSFinalFour","KSFinalAction","KSFinalActAlt","KSFinalEvenBasis","KSFinalEvenTrace","KSFinalNondeg","KSFinalFilter","KSFinalSpectrum","KSFinalProjector","KSFinalMask","KSFinalAdjoint","KSFinalResponse","KSFinalCup","KSFinalForm","KSFinalOmega","KSFinalDetect","KSFinalRead","KSFinalIdentify","KSFinalSkew","KSFinalModel","KSFinalRegular","KSFinalInverse","KSFinalInvariant","KSFinalCoordinates","KSFinalAlternating","KSFinalFourForm","KSFinalCircle","KSFinalVisible","KSFinalInternal","KSFinalPowerCheck"]
SHARP=["KSFinalTriple","KSFinalDegree","KSFinalWitness","KSFinalAmplified","KSFinalCost","KSFinalMeasured","KSFinalTransport","KSFinalFlatten","KSFinalSharp","KSFinalCompanion","KSFinalResidual","KSFinalCostLaw","KSFinalRight","KSFinalBivector","KSFinalSupply","KSFinalFourSigns","KSFinalExact","KSFinalSharpCheck"]
MODULES=BASE+EXTRA+SHARP
SHARPAUDIT=["KSFinal.Triple.Block","KSFinal.Triple.trace","KSFinal.Triple.trace_val","KSFinal.Triple.trace_cyclic","KSFinal.Triple.trace_one","KSFinal.Triple.adj","KSFinal.Triple.adj_entry","KSFinal.Triple.adj_trace","KSFinal.Triple.flipLast","KSFinal.Triple.flipped_sq","KSFinal.Triple.amplify","KSFinal.Triple.adj_fixed","KSFinal.filterPoly","KSFinal.run_as_polynomial","KSFinal.filter_degree","KSFinal.degree_lower","KSFinal.signLevel_injective","KSFinal.Triple.lane","KSFinal.Triple.lane_ne","KSFinal.Triple.test","KSFinal.Triple.test_shift","KSFinal.Triple.off_diag","KSFinal.Triple.test_visible","KSFinal.Triple.masked_sign","KSFinal.Triple.masked_zero","KSFinal.Triple.read","KSFinal.Triple.all_levels","KSFinal.Triple.sharp_degree","KSFinal.Family.restrict","KSFinal.Family.size_power","KSFinal.Family.size_log","KSFinal.Family.trace_letter_zero","KSFinal.Family.proj_one","KSFinal.Family.read_count","KSFinal.Forms.axis_count","KSFinal.Forms.measured_degree","KSFinal.Family.transport","KSFinal.Family.transport_τ","KSFinal.Family.transport_projection","KSFinal.Family.transport_response","KSFinal.Triple.flatten","KSFinal.Triple.enlarged","KSFinal.Triple.trace_flatten","KSFinal.Triple.formBlock","KSFinal.Triple.formBlock_inv","KSFinal.Triple.form","KSFinal.Triple.form_skew","KSFinal.Triple.adj_flatten","KSFinal.Triple.enlarged_axes","KSFinal.Triple.mask_flatten","KSFinal.Triple.response_flatten","KSFinal.Triple.measured_levels","KSFinal.Triple.sharp_packet","KSFinal.Family.Companion","KSFinal.Family.commute_letters","KSFinal.Family.axis_move","KSFinal.Family.common_word","KSFinal.Family.mask_visible","KSFinal.Family.oddLane","KSFinal.Family.signed_tail","KSFinal.Family.point_zero","KSFinal.Family.residual","KSFinal.Family.spectrum_full","KSFinal.Family.degree_barrier","KSFinal.rightMatrix","KSFinal.right_multiply","KSFinal.right_one","KSFinal.right_neg","KSFinal.right_anti","KSFinal.right_unit","KSFinal.right_commute","KSFinal.right_anticommute","KSFinal.right_adjoint_pair","KSFinal.right_transpose","KSFinal.Frame.biv","KSFinal.Frame.biv_val","KSFinal.Frame.biv_unit","KSFinal.Frame.biv_reverse","KSFinal.Frame.biv_commute","KSFinal.Frame.biv_anti_left","KSFinal.Frame.biv_anti_right","KSFinal.Frame.two_commute","KSFinal.Frame.share_first","KSFinal.Frame.share_last","KSFinal.Frame.share_middle","KSFinal.Frame.right_dual","KSFinal.Frame.right_companion","KSFinal.Frame.four_signs","KSFinal.Frame.exact_regular"]
BASEAUDIT=["KSFinal.contract_natural","KSFinal.pullAssociated","KSFinal.change_natural","KSFinal.exterior_natural","KSFinal.injective_map","KSFinal.injective_ι","KSFinal.scaleEven","KSFinal.scaleEven_pair","KSFinal.scaleEven_comp","KSFinal.scaleEquiv","KSFinal.subEven","KSFinal.subEven_pair","KSFinal.subEven_val","KSFinal.subEven_injective","KSFinal.similarity","KSFinal.similarity_pair","KSFinal.similarity_injective","KSFinal.period","KSFinal.period_sq","KSFinal.period_transport","KSFinal.intertwine_period","KSFinal.antipodal","KSFinal.map_antipodal","KSFinal.exterior_antipodal","KSFinal.involute_exterior","KSFinal.exterior_inv_involute","KSFinal.involute_fixed_even","KSFinal.wedge_degree","KSFinal.rightLetter","KSFinal.rightLetter_inj","KSFinal.embedAlt","KSFinal.even_output","KSFinal.conjugate_in","KSFinal.rho","KSFinal.rho_ι","KSFinal.reduce_conj","KSFinal.rho_norm","KSFinal.spinAction","KSFinal.map_spinAction","KSFinal.alt_spinAction","KSFinal.leftAction","KSFinal.leftAction_apply","KSFinal.observe","KSFinal.observe_val","KSFinal.observe_eval","KSFinal.observe_injective","KSFinal.observe_transport","KSFinal.leftAction_inv","KSFinal.fixed_iff_commutes","KSFinal.all_fixed_iff","KSFinal.contract_zero","KSFinal.word","KSFinal.word_val","KSFinal.altWord","KSFinal.word_exterior","KSFinal.word_orthogonal","KSFinal.alternate_word","KSFinal.embed_ιMulti","KSFinal.alternating_formula","KSFinal.normalized_formula","KSFinal.observe_formula","KSFinal.degree_one","KSFinal.letter_unit","KSFinal.swapParity","KSFinal.swapParity_injective","KSFinal.finite_clifford","KSFinal.finite_even","KSFinal.rank_clifford","KSFinal.rank_even","KSFinal.rank_coefficients","KSFinal.vanishes","KSFinal.separate_one","KSFinal.separate_all","KSFinal.Frame","KSFinal.Frame.exists_frame","KSFinal.Frame.test","KSFinal.Frame.letters","KSFinal.Frame.tailWord","KSFinal.Frame.frontWord","KSFinal.Frame.test_unit","KSFinal.Frame.front_unit","KSFinal.Frame.letters_nil","KSFinal.Frame.letters_cons","KSFinal.Frame.letters_unit","KSFinal.Frame.tail_unit","KSFinal.Frame.test_letter","KSFinal.Frame.test_letters","KSFinal.Frame.tail_sign","KSFinal.Frame.separate","KSFinal.Frame.wrap_even","KSFinal.Frame.letters_even","KSFinal.Frame.single_even","KSFinal.Frame.assemble","KSFinal.Frame.assemble_val","KSFinal.Frame.assemble_injective","KSFinal.Frame.assemble_bijective","KSFinal.Frame.expansion","KSFinal.Frame.coeff","KSFinal.Frame.coeff_val","KSFinal.Frame.reconstruct","KSFinal.spinConj","KSFinal.spinConj_val","KSFinal.spinAlt","KSFinal.spinAlt_image","KSFinal.Frame.coeff_unique","KSFinal.Frame.coeff_transport","KSFinal.Frame.decode","KSFinal.Frame.decode_val","KSFinal.Frame.decode_transport","KSFinal.Frame.decode_injective","KSFinal.Frame.fixed_iff","KSFinal.evenPart","KSFinal.evenPart_val","KSFinal.evenPart_fixed","KSFinal.evenPart_mul_left","KSFinal.spinAlt_preimage","KSFinal.Frame.encode","KSFinal.Frame.encode_val","KSFinal.Frame.encode_decode","KSFinal.Frame.encode_transport","KSFinal.Frame.split_end","KSFinal.project_natural","KSFinal.observe_conj","KSFinal.Frame.piece","KSFinal.Frame.piece_val","KSFinal.Frame.piece_transport","KSFinal.Frame.parityIndex","KSFinal.Frame.tail_parity","KSFinal.Frame.coeff_observe","KSFinal.Frame.piece_observe","KSFinal.switchFactor","KSFinal.switch_letter","KSFinal.switchRight","KSFinal.switchRight_val","KSFinal.switchRight_transport","KSFinal.switchRight_observe","KSFinal.Frame.retract","KSFinal.Frame.retract_observe","KSFinal.Frame.retract_transport","KSFinal.split_observe","KSFinal.onPower","KSFinal.onPower_tprod","KSFinal.wedgeQuotient","KSFinal.wedge_tprod","KSFinal.wedge_natural","KSFinal.toTensor_natural","KSFinal.wedge_factorial","KSFinal.altSection","KSFinal.wedge_altSection","KSFinal.altSection_natural","KSFinal.exterior_finite","KSFinal.Frame.Index","KSFinal.Frame.down","KSFinal.Frame.up","KSFinal.Frame.down_transport","KSFinal.Frame.up_transport","KSFinal.Frame.up_down","KSFinal.Frame.sum_up_down","KSFinal.Frame.all_blocks","KSFinal.resolve_tensor","KSFinal.tensor_intertwine","KSFinal.tensor_intertwine_back","KSFinal.Frame.Tensors","KSFinal.Frame.takeBlocks","KSFinal.Frame.joinBlocks","KSFinal.Frame.actBlocks","KSFinal.Frame.take_transport","KSFinal.Frame.join_transport","KSFinal.Frame.recover","KSFinal.Frame.fixed_tensor_iff","KSFinal.Frame.transfer","KSFinal.signs_span","KSFinal.signs_independent","KSFinal.Family","KSFinal.Family.unit","KSFinal.Family.isUnit","KSFinal.Family.τ","KSFinal.Family.shift","KSFinal.Family.τ_mul","KSFinal.Family.τ_one","KSFinal.Family.τ_involution","KSFinal.Family.τ_commute","KSFinal.Family.τ_fixed","KSFinal.Family.τ_letter","KSFinal.Family.label","KSFinal.Family.label_involutive","KSFinal.Family.labelEquiv","KSFinal.Family.letters","KSFinal.Family.word","KSFinal.Family.letters_nil","KSFinal.Family.letters_cons","KSFinal.Family.letters_sign","KSFinal.Family.word_sign","KSFinal.Family.Z","KSFinal.Family.mem_Z","KSFinal.Family.translate_sign","KSFinal.Family.strip","KSFinal.Family.synthesize","KSFinal.Family.synthesize_val","KSFinal.Family.synthesize_single","KSFinal.Family.synthesize_surjective","KSFinal.Family.synthesize_injective","KSFinal.Family.centralExpansion","KSFinal.Family.resolve","KSFinal.Family.rank_central","KSFinal.Family.rank_eight","KSFinal.Family.trace_invariant","KSFinal.Family.trace_odd","KSFinal.Family.trace_cross","KSFinal.Family.trace_coefficient","KSFinal.Family.trace_nonempty","KSFinal.Family.central_nondegenerate","KSFinal.Family.centralTrace","KSFinal.Family.centralTrace_bijective","KSFinal.Family.dual_tests","KSFinal.Family.trace_recovery","KSFinal.Family.matrix_recovery","KSFinal.Family.factor","KSFinal.Family.factor_cons","KSFinal.Family.letters_swap","KSFinal.Family.letters_square","KSFinal.Family.factor_ne","KSFinal.Family.inverse_word","KSFinal.Family.factor_val","KSFinal.Family.Mat32","KSFinal.Family.thirty_two"]
POWERAUDIT=["KSFinal.no_shift","KSFinal.generator_rigid","KSFinal.Family.pair_product","KSFinal.Family.pairs","KSFinal.Family.Z_pair","KSFinal.Family.pairs_words","KSFinal.Family.resolve_odd","KSFinal.Family.trace_same_degree","KSFinal.Family.trace_extract_same_degree","KSFinal.Family.grade_projection","KSFinal.Four.M","KSFinal.Four.C","KSFinal.Four.X","KSFinal.Four.Y","KSFinal.Four.Z","KSFinal.Four.H","KSFinal.Four.A","KSFinal.Four.B","KSFinal.Four.D","KSFinal.Four.valid","KSFinal.Four.symmetry","KSFinal.Four.cup","KSFinal.Four.omega","KSFinal.Four.same_tensor","KSFinal.Four.distinct","KSFinal.Four.no_recovery","KSFinal.act","KSFinal.act_val","KSFinal.act_product","KSFinal.act_square","KSFinal.act_anti","KSFinal.Frame.family","KSFinal.act_word","KSFinal.right_power","KSFinal.actProduct","KSFinal.actProduct_word","KSFinal.actProduct_val","KSFinal.evaluate","KSFinal.evaluate_val","KSFinal.actProduct_alt","KSFinal.Frame.tests","KSFinal.Frame.basisList","KSFinal.Frame.basic","KSFinal.Frame.list_cons","KSFinal.Frame.basic_unit","KSFinal.Frame.tests_head","KSFinal.Frame.tests_pair","KSFinal.Frame.tests_list","KSFinal.Frame.tests_basic","KSFinal.Frame.combine","KSFinal.Frame.combine_injective","KSFinal.Frame.combine_bijective","KSFinal.regularTrace","KSFinal.regularTrace_cyclic","KSFinal.regularTrace_one","KSFinal.Frame.trace_nonempty_basic","KSFinal.Frame.trace_reverse","KSFinal.Frame.dual_exists","KSFinal.Frame.trace_pair_zero","KSFinal.Frame.trace_nondegenerate","KSFinal.filterRun","KSFinal.filterValue","KSFinal.filter_eigen","KSFinal.filter_mem","KSFinal.filter_zero","KSFinal.filter_ne","KSFinal.isolate","KSFinal.recover_by_filter","KSFinal.signLevel","KSFinal.signSpectrum","KSFinal.signal","KSFinal.signal_separated","KSFinal.sum_signs","KSFinal.signal_formula","KSFinal.Family.trace_move","KSFinal.Family.trace_axes","KSFinal.Family.proj","KSFinal.Family.proj_val","KSFinal.Family.proj_commute","KSFinal.Family.proj_letter","KSFinal.Family.proj_idem","KSFinal.Family.sum_axes","KSFinal.Family.sum_on_proj","KSFinal.Family.recover_projector","KSFinal.filter_mask","KSFinal.recover_mask","KSFinal.Adjoint","KSFinal.Adjoint.mask","KSFinal.Adjoint.mask_val","KSFinal.Adjoint.mask_fixed","KSFinal.Adjoint.mask_image","KSFinal.Adjoint.mask_idem","KSFinal.Family.τ_adjoint","KSFinal.Family.proj_adjoint","KSFinal.Family.proj_mask","KSFinal.Family.response","KSFinal.Family.response_val","KSFinal.Family.response_raw","KSFinal.Family.response_mask","KSFinal.Family.single_recovery","KSFinal.Forms.Square","KSFinal.Forms.Fourth","KSFinal.Forms.halfWedge","KSFinal.Forms.contraction","KSFinal.Forms.flip","KSFinal.Forms.by_trace","KSFinal.Forms.side","KSFinal.Forms.side'","KSFinal.Forms.halfWedge_contract","KSFinal.Forms.inv_skew","KSFinal.Forms.adjoint","KSFinal.Forms.adjoint_val","KSFinal.Forms.adjoint_fixed","KSFinal.Forms.adjoint_trace","KSFinal.Forms.skew_input","KSFinal.Forms.skew_axis","KSFinal.Forms.contracted_axis","KSFinal.Forms.packet","KSFinal.Forms.packet_contract","KSFinal.Forms.measure","KSFinal.Forms.measure_val","KSFinal.Forms.tr","KSFinal.Forms.observe_packet","KSFinal.Forms.recover","KSFinal.Forms.generated","KSFinal.filter_on_mask","KSFinal.signal_separated_above","KSFinal.signal_injective","KSFinal.detect_level","KSFinal.Family.proj_range","KSFinal.Family.response_gain","KSFinal.Family.response_eigen","KSFinal.Family.isolate_axes","KSFinal.Family.no_larger_level","KSFinal.Family.read_axes","KSFinal.Family.size_bound","KSFinal.Family.identify","KSFinal.Forms.identifiable","KSFinal.pairing","KSFinal.pairing_val","KSFinal.pairing_spin","KSFinal.rev_even","KSFinal.pairing_skew","KSFinal.pairing_alt","KSFinal.pairing_nondegenerate","KSFinal.pairing_selfadjoint","KSFinal.Frame.matrices","KSFinal.Frame.vector_matrix","KSFinal.Frame.pairing_unit","KSFinal.Frame.pairing_transpose","KSFinal.Frame.matrix_selfadjoint","KSFinal.Frame.pair_spin_matrix","KSFinal.Frame.twist_exists","KSFinal.Frame.matrix_size","KSFinal.Frame.regular_recovery","KSFinal.Frame.sharp","KSFinal.Frame.sharp_val","KSFinal.Frame.sharp_sym","KSFinal.Frame.sharp_unique","KSFinal.Frame.sharp_invariant","KSFinal.Frame.sharp_transport","KSFinal.Frame.inverse","KSFinal.Frame.inverse_sum","KSFinal.Frame.inverse_natural","KSFinal.spin_inv","KSFinal.spin_onto","KSFinal.act_spin","KSFinal.coefficient","KSFinal.coefficient_val","KSFinal.coefficient_natural","KSFinal.Frame.contracted","KSFinal.Frame.fourForm","KSFinal.Frame.contracted_invariant","KSFinal.Frame.four_invariant","KSFinal.Frame.four_independent","KSFinal.Frame.coordinate","KSFinal.Frame.four_coordinates","KSFinal.Frame.common_packet","KSFinal.halfCup","KSFinal.halfCup_val","KSFinal.vanishing_cup","KSFinal.squareAlternating","KSFinal.Frame.form_skew","KSFinal.Frame.alternating","KSFinal.Frame.alternating_val","KSFinal.Frame.alternating_spin","KSFinal.Frame.alternating_independent","KSFinal.pin_pair","KSFinal.pencil_unit","KSFinal.spin_circle","KSFinal.Forms.measure_zero","KSFinal.Forms.packet_nonzero","KSFinal.slots","KSFinal.Frame.regular_packet"]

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
    assert len(set(wants)) == len(wants) == 85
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
    assert ls == set(SHARP), ls ^ set(SHARP)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_sharp_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            body=((ROOT.parent if name in BASE else ROOT.parent/'Power' if name in EXTRA else ROOT)/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in ('KSFinalCheck','KSFinalPowerCheck','KSFinalSharpCheck'):
                print(result,flush=True,end='')
                check_audit(result,BASEAUDIT if name=='KSFinalCheck' else POWERAUDIT if name=='KSFinalPowerCheck' else SHARPAUDIT)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalSharpCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalSharpCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
