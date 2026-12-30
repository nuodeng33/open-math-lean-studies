"""Replay the spectral reconstruction, including the arithmetic and Clifford inputs in a clean directory."""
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
MODULES=["NineEdges","NineCuts","NineData","NineMinor","NineCompute","NineLift","NineProbe","NineSpin","NineMark","KSFullRows","KSFullGauss","KSFullM0","KSFullM1","KSFullM2","KSFullM3","KSFullY0","KSFullY1","KSFullY2","KSFullY3","KSFullX0","KSFullX1","KSFullX2","KSFullX3","KSFullMoment","KSFullPolar","KSFullSix","KSFullCross","KSFullInf","KSFullSigned","KSFullColumns","KSFullClosure","KSFullSpin","KSFullBorder","KSFullMinor","KSFullSlot","KSFullSlots","KSFullOdd","KSFullRead","KSFullTransform","KSFinalExterior","KSFinalScale","KSFinalPeriod","KSFinalParity","KSFinalSpin","KSFinalObserve","KSFinalWords","KSFinalFormula","KSFinalDimension","KSFinalBands","KSFinalFamily","KSFinalSigns","KSFinalCentralizer","KSFinalTrace","KSFinalExtract","KSFinalNorm","KSFinalThirtyTwo","KSFullFilter","KSFullSeparation","KSFullSystems","KSFullBand","KSFullObservable","KSFullAxes","KSFullRational","KSFullDecode","KSFullFrame","KSFullSplit","KSFullAxisSpin","KSFullCoreSpin","KSFullTyped","KSFullHodge","KSFullExtension","KSFullPeriodV","KSFullBridge","KSFullEndpoint","KSFullSpectralAudit"]
AUDITED=["NineTable.grading","NineTable.connect","NineTable.incidence","NineTable.weakCut","NineTable.zeroCut","NineTable.netFormula","NineTable.strictCut","NineTable.posL","NineTable.posR","NineTable.balance","NineTable.allCuts","NineTable.row0","NineTable.row1","NineTable.row2","NineTable.row3","NineTable.row4","NineTable.row5","NineTable.row6","NineTable.row7","NineTable.allGood","NineTable.both","NineTable.normBound","NineTable.masses","NineTable.signCount","NineTable.readings","NineTable.strictFromMinors","NineTable.quadraticReal","NineTable.notZero","NineTable.signedDiamond","NineTable.massTotal","NineTable.probeTotal","NineTable.unitMass","NineTable.unitProbe","NineTable.unscaledRank","NineTable.cliffSq","NineTable.cliffAnti","NineTable.volumeSquare","NineTable.unitCheck","NineTable.fourMoves","NineTable.excludes","NineTable.blocked","NineTable.invert","NineTable.nonzeroProbe","KSFull.count","KSFull.massCheck","KSFull.originalMass","KSFull.mean0","KSFull.block0","KSFull.blockM1","KSFull.blockM2","KSFull.blockM3","KSFull.blockY0","KSFull.blockY1","KSFull.blockY2","KSFull.blockY3","KSFull.blockX0","KSFull.blockX1","KSFull.blockX2","KSFull.blockX3","KSFull.momentY","KSFull.momentX","KSFull.crossQ","KSFull.meanZero","KSFull.slot_a","KSFull.slot_b","KSFull.slot_c","KSFull.slot_d","KSFull.volumeUnfold","KSFull.fourthUnfold","KSFull.evaluateW4","KSFull.swatch","KSFull.swatchMix","KSFull.blockPure","KSFull.blockMix","KSFull.det_acbd","KSFull.det_adbc","KSFull.pureAxes","KSFull.squareDiag","KSFull.axesSix","KSFull.twoRankOne","KSFull.fourRankOne","KSFull.fourPlus","KSFull.mixedUnfold","KSFull.twoDiag","KSFull.fourDiag","KSFull.matrixEq","KSFull.decompose","KSFull.rank0","KSFull.rank2","KSFull.integral","KSFull.closedForm","KSFull.leibniz","KSFull.sumOmega","KSFull.headSquare","KSFull.closedDeriv","KSFull.quickLift","KSFull.fast6","KSFull.fastEq","KSFull.fullEq","KSFull.headMat","KSFull.actTranspose","KSFull.sepTranspose","KSFull.legMat","KSFull.chiMat","KSFull.afterAssoc","KSFull.matAfter","KSFull.right","KSFull.left","KSFull.signedTwo","KSFull.Jmove","KSFull.Xmove","KSFull.headEq","KSFull.legEq","KSFull.lastEq","KSFull.headMove","KSFull.lastMove","KSFull.spinMove","KSFull.legMove","KSFull.metricSquare","KSFull.legTerm","KSFull.omegaInvariant","KSFull.invariant","KSFull.coordEq","KSFull.costEq","KSFull.twistEntry","KSFull.twistOmega","KSFull.calcBlock","KSFull.oldProbe","KSFull.measured","KSFull.packet","KSFull.schur","KSFull.detArr","KSFull.atReplace","KSFull.colArr","KSFull.measuredMix","KSFull.coefficientMatrix","KSFull.borderEq","KSFull.firstMinor","KSFull.secondMinor","KSFull.rowDot","KSFull.slotSum","KSFull.borderTwo","KSFull.borderFour","KSFull.scaled","KSFull.splitGood","KSFull.assemble2","KSFull.expand4","KSFull.assemble4","KSFull.coeff3","KSFull.coeff5","KSFull.flipY","KSFull.byY","KSFull.byX","KSFull.r3","KSFull.r5","KSFull.r4","KSFull.sumOn","KSFull.admissible","KSFull.f0","KSFull.f2","KSFull.f4","KSFull.linearSum","KSFull.transform0","KSFull.transform2","KSFull.transform4","KSFull.transformedEq","KSFull.rawPacket","KSFinal.contract_natural","KSFinal.pullAssociated","KSFinal.change_natural","KSFinal.exterior_natural","KSFinal.injective_map","KSFinal.injective_ι","KSFinal.scaleEven","KSFinal.scaleEven_pair","KSFinal.scaleEven_comp","KSFinal.scaleEquiv","KSFinal.subEven","KSFinal.subEven_pair","KSFinal.subEven_val","KSFinal.subEven_injective","KSFinal.similarity","KSFinal.similarity_pair","KSFinal.similarity_injective","KSFinal.period","KSFinal.period_sq","KSFinal.period_transport","KSFinal.intertwine_period","KSFinal.antipodal","KSFinal.map_antipodal","KSFinal.exterior_antipodal","KSFinal.involute_exterior","KSFinal.exterior_inv_involute","KSFinal.involute_fixed_even","KSFinal.wedge_degree","KSFinal.rightLetter","KSFinal.rightLetter_inj","KSFinal.embedAlt","KSFinal.even_output","KSFinal.conjugate_in","KSFinal.rho","KSFinal.rho_ι","KSFinal.reduce_conj","KSFinal.rho_norm","KSFinal.spinAction","KSFinal.map_spinAction","KSFinal.alt_spinAction","KSFinal.leftAction","KSFinal.leftAction_apply","KSFinal.observe","KSFinal.observe_val","KSFinal.observe_eval","KSFinal.observe_injective","KSFinal.observe_transport","KSFinal.leftAction_inv","KSFinal.fixed_iff_commutes","KSFinal.all_fixed_iff","KSFinal.contract_zero","KSFinal.word","KSFinal.word_val","KSFinal.altWord","KSFinal.word_exterior","KSFinal.word_orthogonal","KSFinal.alternate_word","KSFinal.embed_ιMulti","KSFinal.alternating_formula","KSFinal.normalized_formula","KSFinal.observe_formula","KSFinal.degree_one","KSFinal.letter_unit","KSFinal.swapParity","KSFinal.swapParity_injective","KSFinal.finite_clifford","KSFinal.finite_even","KSFinal.rank_clifford","KSFinal.rank_even","KSFinal.rank_coefficients","KSFinal.signs_span","KSFinal.signs_independent","KSFinal.Family.unit","KSFinal.Family.isUnit","KSFinal.Family.τ","KSFinal.Family.shift","KSFinal.Family.τ_mul","KSFinal.Family.τ_one","KSFinal.Family.τ_involution","KSFinal.Family.τ_commute","KSFinal.Family.τ_fixed","KSFinal.Family.τ_letter","KSFinal.Family.label","KSFinal.Family.label_involutive","KSFinal.Family.labelEquiv","KSFinal.Family.letters","KSFinal.Family.word","KSFinal.Family.letters_nil","KSFinal.Family.letters_cons","KSFinal.Family.letters_sign","KSFinal.Family.word_sign","KSFinal.Family.Z","KSFinal.Family.mem_Z","KSFinal.Family.translate_sign","KSFinal.Family.strip","KSFinal.Family.synthesize","KSFinal.Family.synthesize_val","KSFinal.Family.synthesize_single","KSFinal.Family.synthesize_surjective","KSFinal.Family.synthesize_injective","KSFinal.Family.centralExpansion","KSFinal.Family.resolve","KSFinal.Family.rank_central","KSFinal.Family.rank_eight","KSFinal.Family.trace_invariant","KSFinal.Family.trace_odd","KSFinal.Family.trace_cross","KSFinal.Family.trace_coefficient","KSFinal.Family.trace_nonempty","KSFinal.Family.central_nondegenerate","KSFinal.Family.centralTrace","KSFinal.Family.centralTrace_bijective","KSFinal.Family.dual_tests","KSFinal.Family.trace_recovery","KSFinal.Family.matrix_recovery","KSFinal.Family.factor","KSFinal.Family.factor_cons","KSFinal.Family.letters_swap","KSFinal.Family.letters_square","KSFinal.Family.factor_ne","KSFinal.Family.inverse_word","KSFinal.Family.factor_val","KSFinal.Family.Mat32","KSFinal.Family.thirty_two","KSSpectrum.poly_cons","KSSpectrum.eval","KSSpectrum.roots_exact","KSSpectrum.separated","KSSpectrum.addJoint","KSSpectrum.subJoint","KSSpectrum.splitAll","KSSpectrum.band_apply","KSSpectrum.spectrum","KSSpectrum.vanish","KSSpectrum.invisible","KSSpectrum.visible","KSSpectrum.isolate","KSSpectrum.normalize_ne","KSSpectrum.transport","KSClifford.System.recoverAxis","KSClifford.System.skewP","KSClifford.System.skewDual","KSClifford.System.adjoint","KSClifford.System.goodE","KSClifford.System.goodAdd","KSClifford.System.goodSub","KSClifford.System.goodSmul","KSClifford.System.goodSum","KSClifford.System.goodSymm","KSClifford.System.traceSymm","KSClifford.System.reflectApply","KSClifford.System.reflectGood","KSClifford.System.reflectTrace","KSClifford.System.involutions","KSClifford.System.commuting","KSClifford.System.trace_axes","KSClifford.System.reflect_axis","KSClifford.System.band_axis","KSClifford.System.band_trace","KSClifford.System.signal_apply","KSClifford.System.signal_axis","KSClifford.System.signal_sq","KSClifford.System.post","KSClifford.System.pre","KSClifford.System.signalSymm","KSClifford.System.preserved","KSClifford.conSquare","KSClifford.conAdd","KSClifford.conScale","KSClifford.System.conOmega","KSClifford.System.formula","KSClifford.System.identity_unscaled","KSClifford.System.projection","KSClifford.System.fixed","KSClifford.System.decoder_range","KSFull.signedComp","KSFull.signedDiag","KSFull.epsSq","KSFull.skewP","KSFull.skewChi","KSFull.squareChi","KSFull.mulDual","KSFull.dualMul","KSFull.eColumn","KSFull.eSquare","KSFull.eAnti","KSFull.eTrace","KSFull.axesOmega","KSFull.rational_apply","KSFull.rational_smul","KSFull.rational_trace","KSFull.rational_transpose","KSFull.qsquare","KSFull.qanti","KSFull.qtrace","KSFull.pairAxis","KSFull.pairAdd","KSFull.pairRight","KSFull.pairScale","KSFull.pairScaleRight","KSFull.qprojApply","KSFull.qprojAxis","KSFull.qprojId","KSFull.actualP","KSFull.actualInv","KSFull.measuredOmega","KSFull.actualOmega","KSFull.decode","KSFull.decodePlane","KSFull.decodeId","KSFull.actualSlope","KSFull.actualRoots","KSFull.keepProps","KSFull.nuV_ne","KSFull.pairPos","KSFull.pairComp","KSFull.pairMixed","KSFull.pairComm","KSFull.pairLoose","KSFull.pairV","KSFull.pairVPos","KSFull.qprojV","KSFull.qprojPos","KSFull.antiAxis","KSFull.antiFull","KSFull.eV_square","KSFull.eV_anti","KSFull.omitPosApply","KSFull.posGone","KSFull.eV_fixed","KSFull.changePair","KSFull.posSplit","KSFull.nineSum","KSFull.nineSplit","KSFull.eightSplit","KSFull.weightedFixed","KSFull.eightProjection","KSFull.eightRange","KSFull.weightedInverse","KSFull.independentE","KSFull.eLink","KSFull.generator","KSFull.generatorProduct","KSFull.centerE","KSFull.qCenter","KSClifford.System.plane_apply","KSClifford.System.liftCompat","KSClifford.System.antiLetters","KSClifford.System.letter_anti","KSClifford.System.clifford","KSClifford.System.vecSquare","KSClifford.System.swap","KSClifford.System.complex","KSClifford.System.dChi","KSClifford.System.dPlane","KSClifford.System.dLetter","KSClifford.System.dPerpendicular","KSClifford.read₂_weight","KSClifford.read₂_invariant","KSClifford.read₂_prod","KSClifford.read₄_square","KSClifford.read₄_linear","KSClifford.read₄_sum","KSClifford.pureLinear","KSClifford.pairZero","KSClifford.pureSquare","KSClifford.System.readPlane","KSClifford.System.readOmega","KSClifford.System.pureChi","KSClifford.System.purePlane","KSClifford.System.weightedPair","KSClifford.System.weightedLink","KSClifford.System.pureOmega","KSFull.change_apply","KSFull.change_transpose","KSFull.change_smul","KSFull.fibreP","KSFull.fibreNu","KSFull.fibreOmega","KSFull.fibreChi","KSFull.overField","KSFull.arbitraryPlane","KSFull.signs","KSFull.dotF","KSFull.normalSquare","KSFull.perpNormal","KSFull.isometryV","KSFull.normalMatrix","KSFull.expandV","KSFull.normalPlane","KSFull.allFrames","KSFull.fourCentral","KSFull.splitFull","KSFull.fullCoordinates","KSFull.centralVec","KSFull.centralPeriod","KSFull.normalPeriod","KSFull.spectralCoordinates","KSFull.periodPacket"]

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
    assert len(set(wants)) == len(wants) == 130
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
    ap.add_argument('--nine',type=Path,default=ROOT.parent/'Nine')
    ap.add_argument('--packet',type=Path,default=ROOT.parent/'KSFull')
    ap.add_argument('--final',type=Path,default=ROOT.parent/'KSFinal')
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
    with tempfile.TemporaryDirectory(prefix='ksfull_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        packet = set(["KSFullRows","KSFullGauss","KSFullM0","KSFullM1","KSFullM2","KSFullM3","KSFullY0","KSFullY1","KSFullY2","KSFullY3","KSFullX0","KSFullX1","KSFullX2","KSFullX3","KSFullMoment","KSFullPolar","KSFullSix","KSFullCross","KSFullInf","KSFullSigned","KSFullColumns","KSFullClosure","KSFullSpin","KSFullBorder","KSFullMinor","KSFullSlot","KSFullSlots","KSFullOdd","KSFullRead","KSFullTransform"])
        direct = {}
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder = (args.nine if name.startswith('Nine') else args.packet if name in packet else
                      args.final if name.startswith('KSFinal') else ROOT)
            body=(folder/rel).read_bytes()
            direct[name]={n for n in re.findall(r'^import ([\w.]+)\s*$',body.decode('utf-8-sig'),re.M)
                          if n in MODULES}
            assert direct[name] <= direct.keys() - {name}, (name,direct[name])
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='KSFullSpectralAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        active=set()
        remain=['KSFullSpectralAudit']
        while remain:
            key=remain.pop()
            if key in active:
                continue
            active.add(key)
            remain.extend(direct[key])
        assert active==set(MODULES),active^set(MODULES)
        print('Local import closure PASS:',len(active),'modules',flush=True)
        print('leanchecker --fresh KSFullSpectralAudit',flush=True)
        print(run([checker,'--verbose','--fresh','KSFullSpectralAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
