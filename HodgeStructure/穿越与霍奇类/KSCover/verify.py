"""Check the full deck lattice, translated normal charts and sixteen-dimensional local incidence arrows."""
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
MODULES=["NineEdges","NineCuts","NineData","NineMinor","NineCompute","NineLift","NineProbe","NineSpin","NineMark","KSFullRows","KSFullGauss","KSFullM0","KSFullM1","KSFullM2","KSFullM3","KSFullY0","KSFullY1","KSFullY2","KSFullY3","KSFullX0","KSFullX1","KSFullX2","KSFullX3","KSFullMoment","KSFullPolar","KSFullSix","KSFullCross","KSFullInf","KSFullSigned","KSFullColumns","KSFullClosure","KSFullSpin","KSFullBorder","KSFullMinor","KSFullSlot","KSFullSlots","KSFullOdd","KSFullRead","KSFullTransform","KSFullFilter","KSFullSeparation","KSFullSystems","KSFullBand","KSFullObservable","KSFullAxes","KSFullRational","KSFullDecode","KSFullFrame","KSFullSplit","KSFullAxisSpin","KSFullCoreSpin","KSFullTyped","KSFullHodge","KSFullExtension","KSFullPeriodV","KSFullReflection","KSFullOrbit","KSFullDense","KSFullCovariant","KSFullConformal","KSFullRationalMove","KSFullReach","KSFullThreePlane","KSFullNormals","KSFullOriented","KSFullTurns","KSFullAnchor","KSFullEnergy","KSFullDefect","KSFullCharge","KSFullMetric","KSFullIntegral","KSFullTransport","KSFullCalibrate","KSFullVolume","KSFullOrientMetric","KSFullUnit","KSFullPositive","KSFullMetricOpen","KSFullFredholm","KSFullTriangular","KSFullGauge","KSFullStages","KSFullTravel","KSFullOpen","KSFullSandwich","KSFullPolarized","KSFullPullPolar","KSFullMarked","KSFullPower","KSFullDenom","KSFullAdditive","KSFullComplex","KSFullLattice","KSFullCharts","KSFullLie","KSFullMorph","KSFullIsogeny","KSFullRiemann","KSFullThetaSquare","KSFullThetaObstruction","KSFullThetaSeed","KSFullThetaPeriod","KSFullThetaDeck","KSFullThetaTrace","KSFullThetaSimple","KSFullThetaHom","KSFullThetaIndex","KSFullThetaCoordinates","KSFullThetaLink","KSFullThetaAtlas","KSFullThetaBundle","KSFullThetaLift","KSFullThetaGaussian","KSFullThetaDouble","KSFullThetaTwist","KSFullThetaTwistedBundle","KSFullThetaDivisor","KSFullThetaIsogeny","KSFullThetaDegree","KSFullThetaMirror","KSFullThetaReverse","KSFullThetaOffset","KSFullThetaAction","KSFullThetaChartHom","KSFullThetaSection","KSFullThetaEnd","KSFullThetaAll","KSFullSigmaProduct","KSFullSigmaZeros","KSFullSigmaLift","KSFullSigmaRemove","KSFullSigmaDegree","KSFullSigmaPositive","KSFullSigmaLine","KSFullSigmaBiadd","KSFullSigmaPair","KSFullSigmaScale","KSFullSigmaVector","KSFullSigmaReject","KSFullSigmaTranslate","KSFullSigmaOrbit","KSFullSigmaSlope","KSFullSigmaAdjoint","KSFullSigmaTwist","KSFullSigmaSubgroup","KSFullSigmaInvariant","KSFullSigmaIntersection","KSFullSigmaFull","KSFullOuterDual","KSFullOuterTensor","KSFullOuterSlots","KSFullOuterSlice","KSFullOuterScalar","KSFullOuterEnd","KSFullOuterRows","KSFullOuterIndependent","KSFullOuterAmbient","KSFullOuterSupport","KSFullOuterAffine","KSFullOuterTable","KSFullOuterPairs","KSFullOuterChart","KSFullOuterPeriodic","KSFullOuterBundle","KSFullOuterLift","KSFullOuterTrue","KSFullOuterLive","KSFullOuterLeaf","KSFullOuterLevel","KSFullOuterConnected","KSFullOuterFinal","KSFullHeightLine","KSFullHeightProduct","KSFullHeightTriangular","KSFullHeightRows","KSFullHeightWeights","KSFullHeightColumn","KSFullHeightFilter","KSFullHeightMarks","KSFullHeightCarrier","KSFullHeightLinear","KSFullHeightMaps","KSFullHeightHolomorphic","KSFullHeightGeo","KSFullHeightAxis","KSFullHeightIdentify","KSFullHeightActual","KSFullHeightCompare","KSFullHeightWitness","KSFullTwoDiff","KSFullBlocks","KSFullFiltered","KSFullIdempotents","KSFullComposition","KSFullCorrect","KSFullFiniteMC","KSFullGridSigns","KSFullGridProducts","KSFullIntegrate","KSFullGreen","KSFullLabels","KSFullStrict","KSFullBranches","KSFullTower","KSFullMultiplicity","KSFullEuler","KSFullRank","KSFullTagTorsion","KSFullTagExtra","KSFullTagGroup","KSFullTagShapes","KSFullTagLevel","KSFullTagCover","KSFullTagState","KSFullTagSplit","KSFullTagLeaves","KSFullTagComponents","KSFullTagRelations","KSFullTagIncidence","KSFullTagSlope","KSFullTagCombine","KSFullLines","KSFullLocalArrows","KSFullSixPaths","KSFullKoszul","KSFullKoszulPair","KSFullRegular","KSFullResolve","KSFullMiddle","KSFullCoordinates","KSFullLocalProducts","KSFullHom","KSFullHomAction","KSFullFree","KSFullCoefficient","KSFullNormalChart","KSFullClosedArrows","KSFullYoneda","KSFullInvolution","KSFullCrossing","KSFullResidue","KSFullDegree","KSFullAtlas","KSFullDescent","KSFullQuotient","KSFullRestriction","KSFullEntry","KSFullContact","KSFullCover","KSFullGlue","KSFullLifting","KSFullPairLift","KSFullWitnesses","KSFullNerve","KSFullVertical","KSFullCech","KSFullRepeated","KSFullAffine","KSFullLocalEndpoint","KSFullDualRow","KSFullDual","KSFullOuter","KSFullChains","KSFullNull","KSFullLegs","KSFullVeilCharge","KSFullVeilSlots","KSFullVeilBalance","KSFullVeilWindow","KSFullVeilLinear","KSFullVeilJoint","KSFullVeilCharacter","KSFullVeilAutomorphy","KSFullVeilTensor","KSFullVeilQuotient","KSFullVeilCompare","KSFullVeilAssignments","KSFullGermRegular","KSFullGermDense","KSFullGermIntegral","KSFullGermDivision","KSFullGermRing","KSFullGermPrincipal","KSFullGermRestriction","KSFullGermClasses","KSFullGermLocal","KSFullHolInversion","KSFullHolCoordinate","KSFullHolFibres","KSFullHolGerms","KSFullHolActual","KSFullCovBasis","KSFullCovTensor","KSFullCovEnter","KSFullCovLeave","KSFullCovComposite","KSFullCovTransition","KSFullCovOverlap","KSFullCovDescent","KSFullCovLocal","KSFullCovAnalytic","KSFullCovCharts","KSFullCovNatural","KSFullCovOutput","KSFullPatchSplit","KSFullPatchTransform","KSFullPatchAnalytic","KSFullPatchAtlas","KSFullPatchHyperplanes","KSFullPatchStraight","KSFullPatchResidue","KSFullPatchParameters","KSFullPatchRows","KSFullPatchUniversal","KSFullPatchGauges","KSFullPatchArrows","KSFullPatchComplete","KSFullLiveDual","KSFullLiveMaps","KSFullLiveSides","KSFullLiveMeeting","KSFullLiveGraph","KSFullLiveNegative","KSFullLiveSupport","KSFullAmbientStep","KSFullAmbientRetract","KSFullAmbientBase","KSFullAmbientDetect","KSFullAmbientHol","KSFullAmbientProjection","KSFullAmbientDual","KSFullAmbientSides","KSFullAmbientPlaces","KSFullAmbientSector","KSFullAmbientScenes","KSFullAmbientCoupling","KSFullDeckEntire","KSFullDeckNormal","KSFullDeckKernel","KSFullDeckMaps","KSFullDeckSections","KSFullDeckShift","KSFullDeckAction","KSFullDeckSimplices","KSFullDeckNerve","KSFullDeckClass","KSFullDeckSlot","KSFullDeckReverse","KSFullDeckSystem","KSFullDeckMatrix","KSFullDeckFrame","KSFullDeckActive","KSFullDeckRoute","KSFullDeckRestriction","KSFullDeckGlobal","KSFullDeckOrbit","KSFullDeckTangent","KSFullDeckEndpoints","KSFullReframeLift","KSFullReframePush","KSFullReframeRead","KSFullReframeField","KSFullReframeRows","KSFullReframeWitnesses","KSFullReframeCommon","KSFullReframeReduction","KSFullReframeComparison","KSFullLinkRelations","KSFullLinkCore","KSFullPlaneShifts","KSFullPlaneLattice","KSFullPlaneCells","KSFullPlaneNerve","KSFullPlaneCompare","KSFullPlaneActions","KSFullPlaneTotal","KSFullPlaneReturn","KSFullPlaneEquality","KSFullPlaneLift","KSFullPlaneRecenter","KSFullPlaneEquations","KSFullPlaneExtension","KSFullPlaneMarked","KSFullPlaneFibres","KSFullPlaneActual","KSFullPlaneEight","KSFullPlaneBridge","KSFullPlaneComparison","KSFullPlaneConnections","KSFullPlaneQuotient","KSFullPlaneEndpoint","KSFullCoverAudit"]
AUDITED=["KSAmbient.Step.twice","KSAmbient.Step.flipLive","KSAmbient.Step.appendSquare","KSAmbient.Step.appendChain","KSAmbient.Step.appendClosed","KSAmbient.Step.testLive","KSAmbient.Step.testNext","KSAmbient.Step.square","KSAmbient.Step.extendChain","KSAmbient.Step.extendClosed","KSAmbient.Step.backValue","KSAmbient.Step.backAction","KSAmbient.Step.backCommute","KSAmbient.Step.testBase","KSAmbient.Step.duplicate","KSAmbient.Step.survives","KSAmbient.Step.tensor","KSAmbient.presentsLarge","KSAmbient.forward","KSAmbient.backward","KSAmbient.large","KSAmbient.small","KSAmbient.test","KSAmbient.forgetExtra","KSAmbient.actualF","KSAmbient.actualG","KSAmbient.expand","KSAmbient.turnSquare","KSAmbient.turnChain","KSAmbient.oneFromMany","KSAmbient.concrete","KSAmbient.before","KSAmbient.afterEnd","KSAmbient.criterion","KSAmbient.atZone","KSAmbient.occupied","KSAmbient.sectionTest","KSAmbient.fits","KSAmbient.bandTest","KSAmbient.indexed","KSAmbient.spanning","KSAmbient.selected","KSAmbient.acts","KSAmbient.placed","KSAmbient.arranged","KSAmbient.front","KSAmbient.back","KSAmbient.actualEdge","KSAmbient.atEvery","KSAmbient.along","KSAmbient.negative","KSAmbient.all","KSAmbient.Step.tests","KSAmbient.Step.append","KSAmbient.Step.extend","KSAmbient.Step.back","KSAmbient.Step.strong","KSAmbient.Step.levels","KSAmbient.functions","KSAmbient.transport","KSAmbient.restrict","KSAmbient.forget","KSAmbient.result","KSAmbient.either","KSAmbient.begins","KSAmbient.ends","KSAmbient.scope","KSAmbient.locus","KSAmbient.active","KSAmbient.scene","KSAmbient.left","KSAmbient.right","KSAmbient.assignment","KSDeck.planeZero","KSDeck.nice.fromHol","KSDeck.nice.add","KSDeck.nice.mul","KSDeck.nice.neg","KSDeck.nice.comp","KSDeck.nice.sum","KSDeck.available","KSDeck.smooth","KSDeck.identity","KSDeck.division","KSDeck.whole","KSDeck.monic","KSDeck.drop","KSDeck.keep","KSDeck.quotient","KSDeck.cut","KSDeck.regularPair","KSDeck.retract","KSDeck.ker","KSDeck.second","KSDeck.sequence","KSDeck.vanishes","KSDeck.spectator","KSDeck.allIdeal","KSDeck.projected","KSDeck.landing","KSDeck.fixed","KSDeck.kernel","KSDeck.combinedAt","KSDeck.const","KSDeck.addReg","KSDeck.scale","KSDeck.post","KSDeck.pre","KSDeck.sumReg","KSDeck.scalarReg","KSDeck.regScalar","KSDeck.variableApply","KSDeck.operator","KSDeck.analytic","KSDeck.onPlane","KSDeck.distinct","KSDeck.offsetAdd","KSDeck.offsetZero","KSDeck.fourZero","KSDeck.shiftZero","KSDeck.shiftPlus","KSDeck.shiftPlane","KSDeck.shiftAnalytic","KSDeck.axes","KSDeck.Data.moveValue","KSDeck.Data.moveZero","KSDeck.Data.successive","KSDeck.Data.normalAction","KSDeck.Data.vertical","KSDeck.Data.preserves","KSDeck.cellZero","KSDeck.secondTag","KSDeck.dropSame","KSDeck.shiftSame","KSDeck.firstTag","KSDeck.lastTag","KSDeck.Data.facePair","KSDeck.Data.zeroFaces","KSDeck.Data.compatible","KSDeck.Data.checkLift","KSDeck.Data.allCycles","KSDeck.Data.fromPlane","KSDeck.Data.existsPair","KSDeck.entire","KSDeck.translate","KSDeck.parameters","KSDeck.lies","KSDeck.forwardEntry","KSDeck.backwardEntry","KSDeck.transformed","KSDeck.replaced","KSDeck.System.inverse","KSDeck.System.regular","KSDeck.System.unitRev","KSDeck.System.compRev","KSDeck.System.descends","KSDeck.byEntries","KSDeck.entries","KSDeck.mult","KSDeck.tensor","KSDeck.outer","KSDeck.observed","KSDeck.Frame.backward","KSDeck.Frame.reversed","KSDeck.Frame.zero","KSDeck.Frame.advance","KSDeck.reflection","KSDeck.active","KSDeck.mixed","KSDeck.final","KSDeck.entering","KSDeck.leaving","KSDeck.starting","KSDeck.viaReg","KSDeck.sourceReg","KSDeck.targetReg","KSDeck.viaFixed","KSDeck.sourceFixed","KSDeck.targetFixed","KSDeck.viaEq","KSDeck.sourceEq","KSDeck.targetEq","KSDeck.viaNZ","KSDeck.targetNZ","KSDeck.middleGlobal","KSDeck.sourceGlobal","KSDeck.targetGlobal","KSDeck.inject","KSDeck.inSlots","KSDeck.descends","KSDeck.liftable","KSDeck.represents","KSDeck.orbit","KSDeck.orbitExact","KSDeck.cover","KSDeck.torsor","KSDeck.Data.realize","KSDeck.routes","KSDeck.projectedSlots","KSDeck.all","KSDeck.scalar","KSDeck.normal","KSDeck.reg","KSDeck.fields","KSDeck.coordinates","KSDeck.localChart","KSDeck.Data.move","KSDeck.Data.nerve","KSDeck.Data.equal","KSDeck.rows","KSDeck.slots","KSDeck.step","KSDeck.gauge","KSDeck.System.data","KSDeck.System.hom","KSDeck.Frame.cross","KSDeck.Frame.pair","KSDeck.frame","KSDeck.ambient","KSDeck.between","KSDeck.pairing","KSDeck.planeMap","KSDeck.exhibits","KSDeck.table","KSReframe.correctionValue","KSReframe.correctionPlus","KSReframe.pairCharge","KSReframe.reverseFrame","KSReframe.replaced","KSReframe.vector","KSReframe.enters","KSReframe.leaves","KSReframe.starts","KSReframe.via","KSReframe.launch","KSReframe.arrive","KSReframe.rowVector","KSReframe.onBase","KSReframe.parameter","KSReframe.crossing","KSReframe.firstAt","KSReframe.lastAt","KSReframe.coevaluation","KSReframe.evaluation","KSReframe.initial","KSReframe.last","KSReframe.mixed","KSReframe.first","KSReframe.final","KSReframe.liftValue","KSReframe.covers","KSReframe.singles","KSReframe.allFour","KSReframe.coevaluationFamily","KSReframe.evaluationFamily","KSReframe.matchAt","KSReframe.mixedLive","KSReframe.finalLive","KSReframe.initialMatched","KSReframe.finalMatched","KSReframe.mixedMatched","KSReframe.allMatched","KSReframe.inChart","KSReframe.comparison","KSReframe.restricted","KSReframe.physical","KSReframe.compared","KSReframe.anywhere","KSReframe.correction","KSReframe.canonical","KSReframe.agreement","KSReframe.initialMatch","KSReframe.finalMatch","KSReframe.mixedMatch","KSReframe.paths","KSReframe.joined","KSReframe.atOrigin","KSReframe.localInput","KSLink.synchronize","KSLink.incidence","KSLink.cut","KSLink.all","KSLink.constrained","KSPlane.unpack","KSPlane.release","KSPlane.plus","KSPlane.offsetAdd","KSPlane.offsetZero","KSPlane.shiftZero","KSPlane.shiftPlus","KSPlane.shiftAnalytic","KSPlane.tangential","KSPlane.resetSector","KSPlane.sectorReset","KSPlane.transport","KSPlane.translates","KSPlane.injective","KSPlane.unique","KSPlane.orbit","KSPlane.torsor","KSPlane.towards","KSPlane.one","KSPlane.cellZero","KSPlane.secondTag","KSPlane.dropSame","KSPlane.shiftSame","KSPlane.firstTag","KSPlane.lastTag","KSPlane.nextPair","KSPlane.jumpPair","KSPlane.facePair","KSPlane.recover","KSPlane.shortErase","KSPlane.longErase","KSPlane.inflateFace","KSPlane.restrictFace","KSPlane.inflateAlt","KSPlane.restrictAlt","KSPlane.inflateHorizontal","KSPlane.restrictHorizontal","KSPlane.retract","KSPlane.upDelta","KSPlane.downDelta","KSPlane.upD","KSPlane.downD","KSPlane.upHom","KSPlane.downHom","KSPlane.upCycle","KSPlane.downCycle","KSPlane.upZero","KSPlane.upNonzero","KSPlane.fromZero","KSPlane.atZero","KSPlane.sameSector","KSPlane.sampled","KSPlane.returnZero","KSPlane.downZero","KSPlane.downSame","KSPlane.displaysUp","KSPlane.displaysDown","KSPlane.detected","KSPlane.compare","KSPlane.Lift.unit","KSPlane.Lift.inverse","KSPlane.Lift.inverseVaries","KSPlane.Lift.inverseComp","KSPlane.Lift.relate","KSPlane.Lift.placed","KSPlane.Lift.recovered","KSPlane.Lift.round","KSPlane.Lift.back","KSPlane.Lift.actualFrame","KSPlane.Lift.readAxis","KSPlane.Lift.four","KSPlane.Lift.scales","KSPlane.Lift.equation","KSPlane.Lift.coface","KSPlane.Lift.locus","KSPlane.Extension.backward","KSPlane.Extension.reversed","KSPlane.Extension.zero","KSPlane.Extension.advance","KSPlane.primary","KSPlane.marked.add","KSPlane.marked.sub","KSPlane.Admissible.y","KSPlane.Admissible.z","KSPlane.Admissible.c","KSPlane.Admissible.d","KSPlane.admissible","KSPlane.value","KSPlane.agree","KSPlane.law","KSPlane.zero","KSPlane.Lift.actualIff","KSPlane.Lift.descend","KSPlane.allEight","KSPlane.all","KSPlane.Lift.eval","KSPlane.Lift.upgrade","KSPlane.compared","KSPlane.anywhere","KSPlane.synchronize","KSPlane.incidence","KSPlane.cut","KSPlane.pullPush","KSPlane.pushPull","KSPlane.toCanonical","KSPlane.sameInput","KSPlane.complete","KSPlane.labels","KSPlane.shift","KSPlane.reset","KSPlane.sector","KSPlane.grid","KSPlane.reindex","KSPlane.face","KSPlane.nerve","KSPlane.up","KSPlane.down","KSPlane.displays","KSPlane.exhibits","KSPlane.marked","KSPlane.character","KSPlane.row","KSPlane.ambient","KSPlane.between","KSPlane.pairing","KSPlane.Lift.place","KSPlane.Lift.returning","KSPlane.Lift.axis","KSPlane.Lift.chart","KSPlane.Lift.actual","KSPlane.Lift.geometry","KSPlane.Lift.outputs","KSPlane.Lift.agreement","KSPlane.six","KSPlane.joined","KSPlane.constrained","KSPlane.cycles","KSPlane.cob","KSPlane.push","KSPlane.pull","KSPlane.equivalence"]


def wait_ram():
    """Optional single-host scheduling guard. No effect on the files under test."""
    if os.name!='nt' or os.environ.get('KS_WAIT_FOR_RAM')!='1':
        return
    import time, ctypes as c
    class Info(c.Structure):
        _fields_ = [('cb', c.c_uint32)] + [(n,c.c_size_t) for n in
            ('total','limit','peak','phys','free','cache','kernel','paged','unp','page')] + [
            ('handles',c.c_uint32),('procs',c.c_uint32),('threads',c.c_uint32)]
    psapi=c.WinDLL("psapi",use_last_error=True)
    info=Info()
    info.cb=c.sizeof(info)
    while True:
        if not psapi.GetPerformanceInfo(c.byref(info),info.cb):
            raise c.WinError(c.get_last_error())
        if (info.limit-info.total)*info.page>=9*2**30 and info.free*info.page>=6*2**30:
            return
        time.sleep(4)

def run(cmd, cwd, env):
    wait_ram()
    p=subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,capture_output=True,
                     encoding='utf8',errors='replace')
    if p.returncode:
        print(p.stdout,p.stderr,flush=True)
        raise RuntimeError('command failed '+str(cmd[0])+' '+str(p.returncode))
    return p.stdout+p.stderr

def check_audit(txt):
    seen=set()
    for name,raw in re.findall(r"^'([\w.']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",txt,re.M):
        assert name not in seen,name
        assert {x.strip() for x in raw.split(',') if x.strip()}<=ALLOWED, (name,raw)
        seen.add(name)
    assert seen==set(AUDITED),seen^set(AUDITED)
    print('Axiom audit PASS:',len(seen),'declarations',flush=True)


CHECKS = {"PATHS-AMBIENT.txt":101,"PATHS-DECK.txt":145,"PATHS-REFRAME.txt":89,"PATHS-LINK.txt":35,"PATHS-PLANE.txt":146}

def inspect_paths(dest, env, lean, file, count):
    # This read-only observer is run separately. No theorem imports it.
    body = (ROOT/file).read_bytes()
    wants = re.findall(r'^  proofChain env \x60\x60([\w.]+) \x60\x60([\w.]+)$',body.decode(),re.M)
    assert len(set(wants)) == len(wants) == count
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
    ap.add_argument('--spectral',type=Path,default=ROOT.parent/'KSSpectral')
    ap.add_argument('--motion',type=Path,default=ROOT.parent/'KSMotion')
    ap.add_argument('--energy',type=Path,default=ROOT.parent/'KSEnergy')
    ap.add_argument('--torus',type=Path,default=ROOT.parent/'KSTorus')
    ap.add_argument('--theta',type=Path,default=ROOT.parent/'KSTheta')
    ap.add_argument('--sigma',type=Path,default=ROOT.parent/'KSSigma')
    ap.add_argument('--outer',type=Path,default=ROOT.parent/'KSOuter')
    ap.add_argument('--height',type=Path,default=ROOT.parent/'KSHeight')
    ap.add_argument('--tower',type=Path,default=ROOT.parent/'KSTower')
    ap.add_argument('--tag',type=Path,default=ROOT.parent/'KSTag')
    ap.add_argument('--local',type=Path,default=ROOT.parent/'KSLocal')
    ap.add_argument('--joint',type=Path,default=ROOT.parent/'KSJoint')
    args=ap.parse_args()
    # A separate package KSBoundary has a different standalone module of this name.
    polarized = (args.energy / 'KSFullPolarized.lean').read_bytes().replace(b'\r\n', b'\n')
    assert sha256(polarized).hexdigest()=='c1834fbea34f0d8ae1d103cca3d46ca53199a958ed0a1120279f4e05a15fd006', 'Use KSEnergy/KSFullPolarized.lean'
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
        spectral=set(["KSFullFilter","KSFullSeparation","KSFullSystems","KSFullBand","KSFullObservable","KSFullAxes","KSFullRational","KSFullDecode","KSFullFrame","KSFullSplit","KSFullAxisSpin","KSFullCoreSpin","KSFullTyped","KSFullHodge","KSFullExtension","KSFullPeriodV"])
        motion = set(["KSFullReflection","KSFullOrbit","KSFullDense","KSFullCovariant","KSFullConformal","KSFullRationalMove","KSFullReach","KSFullThreePlane","KSFullNormals","KSFullOriented","KSFullTurns","KSFullAnchor"])
        energy = set(["KSFullEnergy","KSFullDefect","KSFullCharge","KSFullMetric","KSFullIntegral","KSFullTransport","KSFullCalibrate","KSFullVolume","KSFullOrientMetric","KSFullUnit","KSFullPositive","KSFullMetricOpen","KSFullFredholm","KSFullTriangular","KSFullGauge","KSFullStages","KSFullTravel","KSFullOpen","KSFullSandwich","KSFullPolarized","KSFullPullPolar","KSFullMarked","KSFullPower"])
        torus = set(["KSFullDenom","KSFullAdditive","KSFullComplex","KSFullLattice","KSFullCharts","KSFullLie","KSFullMorph","KSFullIsogeny","KSFullRiemann"])
        theta = set(["KSFullThetaSquare","KSFullThetaObstruction","KSFullThetaSeed","KSFullThetaPeriod","KSFullThetaDeck","KSFullThetaTrace","KSFullThetaSimple","KSFullThetaHom","KSFullThetaIndex","KSFullThetaCoordinates","KSFullThetaLink","KSFullThetaAtlas","KSFullThetaBundle","KSFullThetaLift","KSFullThetaGaussian","KSFullThetaDouble","KSFullThetaTwist","KSFullThetaTwistedBundle","KSFullThetaDivisor","KSFullThetaIsogeny","KSFullThetaDegree","KSFullThetaMirror","KSFullThetaReverse","KSFullThetaOffset","KSFullThetaAction","KSFullThetaChartHom","KSFullThetaSection","KSFullThetaEnd","KSFullThetaAll"])
        sigma = set(["KSFullSigmaProduct","KSFullSigmaZeros","KSFullSigmaLift","KSFullSigmaRemove","KSFullSigmaDegree","KSFullSigmaPositive","KSFullSigmaLine","KSFullSigmaBiadd","KSFullSigmaPair","KSFullSigmaScale","KSFullSigmaVector","KSFullSigmaReject","KSFullSigmaTranslate","KSFullSigmaOrbit","KSFullSigmaSlope","KSFullSigmaAdjoint","KSFullSigmaTwist","KSFullSigmaSubgroup","KSFullSigmaInvariant","KSFullSigmaIntersection","KSFullSigmaFull"])
        outer = set(["KSFullOuterDual","KSFullOuterTensor","KSFullOuterSlots","KSFullOuterSlice","KSFullOuterScalar","KSFullOuterEnd","KSFullOuterRows","KSFullOuterIndependent","KSFullOuterAmbient","KSFullOuterSupport","KSFullOuterAffine","KSFullOuterTable","KSFullOuterPairs","KSFullOuterChart","KSFullOuterPeriodic","KSFullOuterBundle","KSFullOuterLift","KSFullOuterTrue","KSFullOuterLive","KSFullOuterLeaf","KSFullOuterLevel","KSFullOuterConnected","KSFullOuterFinal"])
        height = set(["KSFullHeightLine","KSFullHeightProduct","KSFullHeightTriangular","KSFullHeightRows","KSFullHeightWeights","KSFullHeightColumn","KSFullHeightFilter","KSFullHeightMarks","KSFullHeightCarrier","KSFullHeightLinear","KSFullHeightMaps","KSFullHeightHolomorphic","KSFullHeightGeo","KSFullHeightAxis","KSFullHeightIdentify","KSFullHeightActual","KSFullHeightCompare","KSFullHeightWitness"])
        tower = set(["KSFullTwoDiff","KSFullBlocks","KSFullFiltered","KSFullIdempotents","KSFullComposition","KSFullCorrect","KSFullFiniteMC","KSFullGridSigns","KSFullGridProducts","KSFullIntegrate","KSFullGreen","KSFullLabels","KSFullStrict","KSFullBranches","KSFullTower","KSFullMultiplicity","KSFullEuler","KSFullRank"])
        tag = set(["KSFullTagTorsion","KSFullTagExtra","KSFullTagGroup","KSFullTagShapes","KSFullTagLevel","KSFullTagCover","KSFullTagState","KSFullTagSplit","KSFullTagLeaves","KSFullTagComponents","KSFullTagRelations","KSFullTagIncidence","KSFullTagSlope","KSFullTagCombine"])
        local = set(["KSFullLines","KSFullLocalArrows","KSFullSixPaths","KSFullKoszul","KSFullKoszulPair","KSFullRegular","KSFullResolve","KSFullMiddle","KSFullCoordinates","KSFullLocalProducts","KSFullHom","KSFullHomAction","KSFullFree","KSFullCoefficient","KSFullNormalChart","KSFullClosedArrows","KSFullYoneda","KSFullInvolution","KSFullCrossing","KSFullResidue","KSFullDegree","KSFullAtlas","KSFullDescent","KSFullQuotient","KSFullRestriction","KSFullEntry","KSFullContact","KSFullCover","KSFullGlue","KSFullLifting","KSFullPairLift","KSFullWitnesses","KSFullNerve","KSFullVertical","KSFullCech","KSFullRepeated","KSFullAffine","KSFullLocalEndpoint","KSFullDualRow","KSFullDual","KSFullOuter","KSFullChains","KSFullNull","KSFullLegs"])
        joint = set(["KSFullVeilCharge","KSFullVeilSlots","KSFullVeilBalance","KSFullVeilWindow","KSFullVeilLinear","KSFullVeilJoint","KSFullVeilCharacter","KSFullVeilAutomorphy","KSFullVeilTensor","KSFullVeilQuotient","KSFullVeilCompare","KSFullVeilAssignments","KSFullGermRegular","KSFullGermDense","KSFullGermIntegral","KSFullGermDivision","KSFullGermRing","KSFullGermPrincipal","KSFullGermRestriction","KSFullGermClasses","KSFullGermLocal","KSFullHolInversion","KSFullHolCoordinate","KSFullHolFibres","KSFullHolGerms","KSFullHolActual","KSFullCovBasis","KSFullCovTensor","KSFullCovEnter","KSFullCovLeave","KSFullCovComposite","KSFullCovTransition","KSFullCovOverlap","KSFullCovDescent","KSFullCovLocal","KSFullCovAnalytic","KSFullCovCharts","KSFullCovNatural","KSFullCovOutput","KSFullPatchSplit","KSFullPatchTransform","KSFullPatchAnalytic","KSFullPatchAtlas","KSFullPatchHyperplanes","KSFullPatchStraight","KSFullPatchResidue","KSFullPatchParameters","KSFullPatchRows","KSFullPatchUniversal","KSFullPatchGauges","KSFullPatchArrows","KSFullPatchComplete","KSFullLiveDual","KSFullLiveMaps","KSFullLiveSides","KSFullLiveMeeting","KSFullLiveGraph","KSFullLiveNegative","KSFullLiveSupport"])
        direct = {}
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder = (args.nine if name.startswith('Nine') else args.packet if name in packet else
                      args.spectral if name in spectral else args.motion if name in motion else args.energy if name in energy else args.torus if name in torus else args.theta if name in theta else args.sigma if name in sigma else args.outer if name in outer else args.height if name in height else args.tower if name in tower else args.tag if name in tag else args.local if name in local else args.joint if name in joint else ROOT)
            body=(folder/rel).read_bytes()
            direct[name]={n for n in re.findall(r'^import ([\w.]+)\s*$',body.decode('utf-8-sig'),re.M)
                          if n in MODULES}
            assert direct[name] <= direct.keys() - {name}, (name,direct[name])
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='KSFullCoverAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        for file,count in CHECKS.items():
            print(file,flush=True)
            inspect_paths(dest,env,lean,file,count)
        print('Complete proof path audit PASS:',sum(CHECKS.values()),flush=True)
        active=set()
        remain=['KSFullCoverAudit']
        while remain:
            key=remain.pop()
            if key in active:
                continue
            active.add(key)
            remain.extend(direct[key])
        assert active==set(MODULES),active^set(MODULES)
        print('Local import closure PASS:',len(active),'modules',flush=True)
        print('leanchecker --fresh KSFullCoverAudit',flush=True)
        print(run([checker,'--verbose','--fresh','KSFullCoverAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
