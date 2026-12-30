"""Check twelve simultaneously chosen arrows on each side and their signed Cech cup products."""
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
MODULES=["NineEdges","NineCuts","NineData","NineMinor","NineCompute","NineLift","NineProbe","NineSpin","NineMark","KSFullRows","KSFullGauss","KSFullM0","KSFullM1","KSFullM2","KSFullM3","KSFullY0","KSFullY1","KSFullY2","KSFullY3","KSFullX0","KSFullX1","KSFullX2","KSFullX3","KSFullMoment","KSFullPolar","KSFullSix","KSFullCross","KSFullInf","KSFullSigned","KSFullColumns","KSFullClosure","KSFullSpin","KSFullBorder","KSFullMinor","KSFullSlot","KSFullSlots","KSFullOdd","KSFullRead","KSFullTransform","KSFullFilter","KSFullSeparation","KSFullSystems","KSFullBand","KSFullObservable","KSFullAxes","KSFullRational","KSFullDecode","KSFullFrame","KSFullSplit","KSFullAxisSpin","KSFullCoreSpin","KSFullTyped","KSFullHodge","KSFullExtension","KSFullPeriodV","KSFullReflection","KSFullOrbit","KSFullDense","KSFullCovariant","KSFullConformal","KSFullRationalMove","KSFullReach","KSFullThreePlane","KSFullNormals","KSFullOriented","KSFullTurns","KSFullAnchor","KSFullEnergy","KSFullDefect","KSFullCharge","KSFullMetric","KSFullIntegral","KSFullTransport","KSFullCalibrate","KSFullVolume","KSFullOrientMetric","KSFullUnit","KSFullPositive","KSFullMetricOpen","KSFullFredholm","KSFullTriangular","KSFullGauge","KSFullStages","KSFullTravel","KSFullOpen","KSFullSandwich","KSFullPolarized","KSFullPullPolar","KSFullMarked","KSFullPower","KSFullDenom","KSFullAdditive","KSFullComplex","KSFullLattice","KSFullCharts","KSFullLie","KSFullMorph","KSFullIsogeny","KSFullRiemann","KSFullThetaSquare","KSFullThetaObstruction","KSFullThetaSeed","KSFullThetaPeriod","KSFullThetaDeck","KSFullThetaTrace","KSFullThetaSimple","KSFullThetaHom","KSFullThetaIndex","KSFullThetaCoordinates","KSFullThetaLink","KSFullThetaAtlas","KSFullThetaBundle","KSFullThetaLift","KSFullThetaGaussian","KSFullThetaDouble","KSFullThetaTwist","KSFullThetaTwistedBundle","KSFullThetaDivisor","KSFullThetaIsogeny","KSFullThetaDegree","KSFullThetaMirror","KSFullThetaReverse","KSFullThetaOffset","KSFullThetaAction","KSFullThetaChartHom","KSFullThetaSection","KSFullThetaEnd","KSFullThetaAll","KSFullSigmaProduct","KSFullSigmaZeros","KSFullSigmaLift","KSFullSigmaRemove","KSFullSigmaDegree","KSFullSigmaPositive","KSFullSigmaLine","KSFullSigmaBiadd","KSFullSigmaPair","KSFullSigmaScale","KSFullSigmaVector","KSFullSigmaReject","KSFullSigmaTranslate","KSFullSigmaOrbit","KSFullSigmaSlope","KSFullSigmaAdjoint","KSFullSigmaTwist","KSFullSigmaSubgroup","KSFullSigmaInvariant","KSFullSigmaIntersection","KSFullSigmaFull","KSFullOuterDual","KSFullOuterTensor","KSFullOuterSlots","KSFullOuterSlice","KSFullOuterScalar","KSFullOuterEnd","KSFullOuterRows","KSFullOuterIndependent","KSFullOuterAmbient","KSFullOuterSupport","KSFullOuterAffine","KSFullOuterTable","KSFullOuterPairs","KSFullOuterChart","KSFullOuterPeriodic","KSFullOuterBundle","KSFullOuterLift","KSFullOuterTrue","KSFullOuterLive","KSFullOuterLeaf","KSFullOuterLevel","KSFullOuterConnected","KSFullOuterFinal","KSFullHeightLine","KSFullHeightProduct","KSFullHeightTriangular","KSFullHeightRows","KSFullHeightWeights","KSFullHeightColumn","KSFullHeightFilter","KSFullHeightMarks","KSFullHeightCarrier","KSFullHeightLinear","KSFullHeightMaps","KSFullHeightHolomorphic","KSFullHeightGeo","KSFullHeightAxis","KSFullHeightIdentify","KSFullHeightActual","KSFullHeightCompare","KSFullHeightWitness","KSFullTwoDiff","KSFullBlocks","KSFullFiltered","KSFullIdempotents","KSFullComposition","KSFullCorrect","KSFullFiniteMC","KSFullGridSigns","KSFullGridProducts","KSFullIntegrate","KSFullGreen","KSFullLabels","KSFullStrict","KSFullBranches","KSFullTower","KSFullMultiplicity","KSFullEuler","KSFullRank","KSFullTagTorsion","KSFullTagExtra","KSFullTagGroup","KSFullTagShapes","KSFullTagLevel","KSFullTagCover","KSFullTagState","KSFullTagSplit","KSFullTagLeaves","KSFullTagComponents","KSFullTagRelations","KSFullTagIncidence","KSFullTagSlope","KSFullTagCombine","KSFullLines","KSFullLocalArrows","KSFullSixPaths","KSFullKoszul","KSFullKoszulPair","KSFullRegular","KSFullResolve","KSFullMiddle","KSFullCoordinates","KSFullLocalProducts","KSFullHom","KSFullHomAction","KSFullFree","KSFullCoefficient","KSFullNormalChart","KSFullClosedArrows","KSFullYoneda","KSFullInvolution","KSFullCrossing","KSFullResidue","KSFullDegree","KSFullAtlas","KSFullDescent","KSFullQuotient","KSFullRestriction","KSFullEntry","KSFullContact","KSFullCover","KSFullGlue","KSFullLifting","KSFullPairLift","KSFullWitnesses","KSFullNerve","KSFullVertical","KSFullCech","KSFullRepeated","KSFullAffine","KSFullLocalEndpoint","KSFullDualRow","KSFullDual","KSFullOuter","KSFullChains","KSFullNull","KSFullLegs","KSFullVeilCharge","KSFullVeilSlots","KSFullVeilBalance","KSFullVeilWindow","KSFullVeilLinear","KSFullVeilJoint","KSFullVeilCharacter","KSFullVeilAutomorphy","KSFullVeilTensor","KSFullVeilQuotient","KSFullVeilCompare","KSFullVeilAssignments","KSFullGermRegular","KSFullGermDense","KSFullGermIntegral","KSFullGermDivision","KSFullGermRing","KSFullGermPrincipal","KSFullGermRestriction","KSFullGermClasses","KSFullGermLocal","KSFullHolInversion","KSFullHolCoordinate","KSFullHolFibres","KSFullHolGerms","KSFullHolActual","KSFullCovBasis","KSFullCovTensor","KSFullCovEnter","KSFullCovLeave","KSFullCovComposite","KSFullCovTransition","KSFullCovOverlap","KSFullCovDescent","KSFullCovLocal","KSFullCovAnalytic","KSFullCovCharts","KSFullCovNatural","KSFullCovOutput","KSFullPatchSplit","KSFullPatchTransform","KSFullPatchAnalytic","KSFullPatchAtlas","KSFullPatchHyperplanes","KSFullPatchStraight","KSFullPatchResidue","KSFullPatchParameters","KSFullPatchRows","KSFullPatchUniversal","KSFullPatchGauges","KSFullPatchArrows","KSFullPatchComplete","KSFullLiveDual","KSFullLiveMaps","KSFullLiveSides","KSFullLiveMeeting","KSFullLiveGraph","KSFullLiveNegative","KSFullLiveSupport","KSFullAmbientStep","KSFullAmbientRetract","KSFullAmbientBase","KSFullAmbientDetect","KSFullAmbientHol","KSFullAmbientProjection","KSFullAmbientDual","KSFullAmbientSides","KSFullAmbientPlaces","KSFullAmbientSector","KSFullAmbientScenes","KSFullAmbientCoupling","KSFullDeckEntire","KSFullDeckNormal","KSFullDeckKernel","KSFullDeckMaps","KSFullDeckSections","KSFullDeckShift","KSFullDeckAction","KSFullDeckSimplices","KSFullDeckNerve","KSFullDeckClass","KSFullDeckSlot","KSFullDeckReverse","KSFullDeckSystem","KSFullDeckMatrix","KSFullDeckFrame","KSFullDeckActive","KSFullDeckRoute","KSFullDeckRestriction","KSFullDeckGlobal","KSFullDeckOrbit","KSFullDeckTangent","KSFullDeckEndpoints","KSFullReframeLift","KSFullReframePush","KSFullReframeRead","KSFullReframeField","KSFullReframeRows","KSFullReframeWitnesses","KSFullReframeCommon","KSFullReframeReduction","KSFullReframeComparison","KSFullLinkRelations","KSFullLinkCore","KSFullPlaneShifts","KSFullPlaneLattice","KSFullPlaneCells","KSFullPlaneNerve","KSFullPlaneCompare","KSFullPlaneActions","KSFullPlaneTotal","KSFullPlaneReturn","KSFullPlaneEquality","KSFullPlaneLift","KSFullPlaneRecenter","KSFullPlaneEquations","KSFullPlaneExtension","KSFullPlaneMarked","KSFullPlaneFibres","KSFullPlaneActual","KSFullPlaneEight","KSFullPlaneBridge","KSFullPlaneComparison","KSFullPlaneConnections","KSFullPlaneQuotient","KSFullPlaneEndpoint","KSFullUnaryFaces","KSFullUnaryProduct","KSFullUnaryRepresentation","KSFullUnarySolve","KSFullUnaryHomogeneous","KSFullUnaryLetters","KSFullUnaryCoupling","KSFullUnaryClosed","KSFullUnaryGrid","KSFullUnaryMask","KSFullUnaryField","KSFullUnaryCycle","KSFullUnarySwap","KSFullUnaryRegular","KSFullUnaryActual","KSFullUnaryBilinear","KSFullUnaryRealized","KSFullArrowSingle","KSFullArrowMovement","KSFullArrowInputs","KSFullArrowOnce","KSFullArrowProduct","KSFullArrowMixed","KSFullArrowEnds","KSFullArrowIndividual","KSFullSinglePull","KSFullSingleLattice","KSFullSingleRepresentation","KSFullSingleMatrix","KSFullSingleChange","KSFullSingleGate","KSFullSingleTwelve","KSFullSingleTransition","KSFullSingleEndpoint","KSFullSingleCompare","KSFullSingleArgument","KSFullSingleCut","KSFullSingleSpecialize","KSFullSingleAll","KSFullReceiptCenters","KSFullReceiptPoints","KSFullReceiptCompare","KSFullReceiptSelection","KSFullReceiptAll","KSFullCobZero","KSFullCobSame","KSFullCobStabilizer","KSFullTurnFrame","KSFullTurnLift","KSFullTurnCompare","KSFullTurnRule","KSFullTurnModels","KSFullTurnRoutes","KSFullTurnEndpoints","KSFullOperatorDuality","KSFullOperatorSupported","KSFullOperatorInterchange","KSFullOperatorSheets","KSFullOperatorMiddle","KSFullOperatorSource","KSFullOperatorTarget","KSFullOperatorOrient","KSFullCellRead","KSFullCellProducts","KSFullCellEvaluation","KSFullCellNormal","KSFullCellDual","KSFullCellBackward","KSFullCellVertical","KSFullCellUnary","KSFullCellAll","KSFullDgSigns","KSFullDgHorizontal","KSFullDgVertical","KSFullDgAssociative","KSFullDgRoute","KSFullDgScale","KSFullDgCanonical","KSFullDgProducts","KSFullDgNormal","KSFullDgDual","KSFullDgBackward","KSFullDgAll","KSFullCupAudit"]
AUDITED=["KSUnary.skip","KSUnary.reach","KSUnary.past","KSUnary.head","KSUnary.deltaZero","KSUnary.deltaOne","KSUnary.deltaTwo","KSUnary.depends","KSUnary.leftSum","KSUnary.rightSum","KSUnary.leibniz","KSUnary.deltaNeg","KSUnary.Action.translate","KSUnary.Action.boundary","KSUnary.Action.cancels","KSUnary.Pair.nextPair","KSUnary.Pair.final","KSUnary.Pair.solve","KSUnary.Pair.criterion","KSUnary.Pair.nonempty","KSUnary.Action.highEq","KSUnary.Action.midEq","KSUnary.Action.lowEq","KSUnary.Action.highD","KSUnary.Action.midD","KSUnary.Action.lowD","KSUnary.sumTwo","KSUnary.Arrow.focus","KSUnary.Arrow.equivariance","KSUnary.Arrow.low","KSUnary.Arrow.left","KSUnary.Arrow.right","KSUnary.Arrow.high","KSUnary.total","KSUnary.Coupling.focus","KSUnary.Coupling.transport","KSUnary.Coupling.step","KSUnary.Arrow.boundary","KSUnary.Coupling.closed","KSUnary.Coupling.top","KSUnary.wordAt","KSUnary.wordZero","KSUnary.wordErase","KSUnary.shifted","KSUnary.vertical","KSUnary.project","KSUnary.selected","KSUnary.Cochain.moves","KSUnary.Cochain.alt","KSUnary.Cochain.totalFace","KSUnary.Cochain.degree","KSUnary.Cochain.atZero","KSUnary.Cochain.atNext","KSUnary.Cochain.cycle","KSUnary.Cochain.top","KSUnary.pure","KSUnary.pairCycle","KSUnary.inverted","KSUnary.linearTwist","KSUnary.commuteTwist","KSUnary.Cochain.swappedTop","KSUnary.reversedCycle","KSUnary.equation","KSUnary.differs","KSUnary.locus","KSUnary.scalarIdeal","KSUnary.regularBack","KSUnary.regularPi","KSUnary.legitimate","KSUnary.sectionIdeal","KSUnary.fullIdeal","KSUnary.extension","KSUnary.chooseArrow","KSUnary.detected","KSUnary.ProductRule.regular","KSUnary.ProductRule.scaleLeft","KSUnary.ProductRule.scaleRight","KSUnary.ProductRule.closed","KSUnary.ProductRule.constant","KSUnary.ProductRule.actual","KSUnary.delta","KSUnary.cup","KSUnary.order","KSUnary.Action.equivariant","KSUnary.Action.one","KSUnary.Action.two","KSUnary.Pair.extendsAt","KSUnary.Pair.nonzero","KSUnary.Arrow.letter","KSUnary.Coupling.entry","KSUnary.Coupling.value","KSUnary.word","KSUnary.transport","KSUnary.mask","KSUnary.Cochain.row","KSUnary.Cochain.swap","KSUnary.equations","KSUnary.pair","KSUnary.realizes","KSUnary.ProductRule.output","KSUnary.ProductRule.combine","KSUnary.ProductRule.packed","KSUnary.ProductRule.multiply","KSUnary.applyRule","KSUnary.composeRule","KSArrow.leg","KSArrow.firstMixed","KSArrow.lastMixed","KSArrow.firstEdge","KSArrow.lastEdge","KSArrow.startVertex","KSArrow.finalVertex","KSArrow.entrance","KSArrow.departure","KSArrow.beginning","KSArrow.completion","KSArrow.choose","KSArrow.inLift","KSArrow.outLift","KSArrow.fromLift","KSArrow.toLift","KSArrow.present","KSArrow.entered","KSArrow.leftPresent","KSArrow.firstPresent","KSArrow.lastPresent","KSArrow.separate","KSArrow.successful","KSArrow.centre","KSArrow.middleFull","KSArrow.meet","KSArrow.first","KSArrow.last","KSArrow.firstFull","KSArrow.lastFull","KSArrow.early","KSArrow.late","KSArrow.individual","KSArrow.enter","KSArrow.leave","KSArrow.start","KSArrow.finish","KSArrow.Realization","KSArrow.success","KSArrow.innerRule","KSArrow.middle","KSArrow.bright","KSArrow.initial","KSArrow.final","KSArrow.enters","KSArrow.exits","KSArrow.checked","KSSingle.reflect","KSSingle.test","KSSingle.held","KSSingle.preserves","KSSingle.atInput","KSSingle.regular","KSSingle.commuting","KSSingle.available","KSSingle.testKey","KSSingle.moved","KSSingle.lower","KSSingle.upper","KSSingle.mapped","KSSingle.here","KSSingle.moves","KSSingle.cut","KSSingle.currentC","KSSingle.currentD","KSSingle.currentY","KSSingle.currentZ","KSSingle.incoming","KSSingle.outgoing","KSSingle.ambient","KSSingle.replacement","KSSingle.enterAt","KSSingle.leaveAt","KSSingle.fromAt","KSSingle.toAt","KSSingle.existsTwelve","KSSingle.unpacked","KSSingle.natural","KSSingle.exchangeAdd","KSSingle.moveRegular","KSSingle.transferAction","KSSingle.indexValue","KSSingle.moveShift","KSSingle.equationAt","KSSingle.follow","KSSingle.actualCoord","KSSingle.coordsMove","KSSingle.markValue","KSSingle.markIndex","KSSingle.normalMove","KSSingle.rowMove","KSSingle.both","KSSingle.measuredMove","KSSingle.matchesSelf","KSSingle.incomingMove","KSSingle.outgoingMove","KSSingle.ambientMove","KSSingle.enteringMove","KSSingle.leavingMove","KSSingle.self","KSSingle.enterValue","KSSingle.leaveValue","KSSingle.enterRestrict","KSSingle.leaveRestrict","KSSingle.aligns","KSSingle.nonzero","KSSingle.mainNonzero","KSSingle.Twelve.before","KSSingle.Twelve.after","KSSingle.Twelve.every","KSSingle.all","KSSingle.twoSides","KSSingle.Pull.apply","KSSingle.project","KSSingle.action","KSSingle.measured","KSSingle.entering","KSSingle.leaving","KSSingle.closing","KSSingle.move","KSSingle.transfer","KSSingle.feed","KSSingle.pull","KSSingle.select","KSSingle.stay","KSSingle.Twelve.middle","KSSingle.Twelve.opening","KSSingle.Twelve.closing","KSSingle.Twelve.alive","KSSingle.Twelve.composed","KSSingle.Twelve.cancels","KSReceipt.centers","KSReceipt.entering","KSReceipt.leaving","KSReceipt.passing","KSReceipt.compared","KSReceipt.anywhere","KSReceipt.synchronize","KSReceipt.incidence","KSReceipt.cut","KSReceipt.independent","KSReceipt.complete","KSReceipt.evaluate","KSReceipt.entrance","KSReceipt.exit","KSReceipt.between","KSReceipt.paths","KSReceipt.joined","KSReceipt.constrained","KSReceipt.proofFor","KSCob.exactness","KSCob.detected","KSCob.same","KSCob.uniqueness","KSCob.congruent","KSCob.nonzero","KSCob.shiftValue","KSCob.normal","KSCob.fixes","KSCob.torsor","KSCob.all","KSCob.null","KSCob.subtract","KSCob.survives","KSCob.differsByBoundary","KSTurn.Map.inverse","KSTurn.Map.commutes","KSTurn.Map.survives","KSTurn.equalClasses","KSTurn.Diagram.reverseActual","KSTurn.start","KSTurn.between","KSTurn.finish","KSTurn.starts","KSTurn.via","KSTurn.ends","KSTurn.all","KSTurn.actual","KSTurn.dual","KSTurn.evaluation","KSTurn.transpose","KSTurn.Map.apply","KSTurn.Map.pulls","KSTurn.Map.reverse","KSTurn.Diagram.reversed","KSTurn.reverseStart","KSTurn.reverseMiddle","KSTurn.reverseEnd","KSTurn.first","KSTurn.middle","KSTurn.final","KSTurn.reverseOK","KSOperator.fromOneD","KSOperator.intoOneD","KSOperator.fromOneTop","KSOperator.intoOneTop","KSOperator.removeD","KSOperator.adjoinD","KSOperator.removeTop","KSOperator.adjoinTop","KSOperator.swapD","KSOperator.swapGrade","KSOperator.remainD","KSOperator.addBackD","KSOperator.remainTop","KSOperator.addBackTop","KSOperator.masked","KSOperator.maskSwap","KSOperator.twice","KSOperator.interchange","KSOperator.parityAt","KSOperator.middleFormula","KSOperator.middleDegree","KSOperator.initialFormula","KSOperator.precomp","KSOperator.switchSource","KSOperator.initialRightFormula","KSOperator.finalRightFormula","KSOperator.postcomp","KSOperator.switchTarget","KSOperator.finalFormula","KSOperator.chooseTwice","KSOperator.chooseMask","KSOperator.beginMapDegree","KSOperator.endMapDegree","KSOperator.fromOne","KSOperator.intoOne","KSOperator.remove","KSOperator.adjoin","KSOperator.swapped","KSOperator.remain","KSOperator.addBack","KSOperator.sheet","KSOperator.profile","KSOperator.weave","KSOperator.middle","KSOperator.initial","KSOperator.initialRight","KSOperator.final","KSOperator.finalRight","KSOperator.choose","KSOperator.beginMap","KSOperator.endMap","KSCell.twistEval","KSCell.maskEval","KSCell.openSlot","KSCell.readout","KSCell.start","KSCell.between","KSCell.finish","KSCell.forward","KSCell.turnStart","KSCell.turnMiddle","KSCell.turnEnd","KSCell.backward","KSCell.coherence","KSCell.one","KSCell.source","KSCell.target","KSCell.all","KSCell.take","KSCell.letters","KSCell.before","KSCell.after","KSCell.suffix","KSCell.asFunction","KSCell.left","KSCell.atStart","KSCell.atMiddle","KSCell.atEnd","KSCell.right","KSCell.difference","KSCell.differential","KSCell.proven","KSDg.sum","KSDg.square","KSDg.next","KSDg.splitLeft","KSDg.sign","KSDg.applied","KSDg.terms","KSDg.offset","KSDg.balance","KSDg.factor","KSDg.horizontalD","KSDg.homDScale","KSDg.homDFactors","KSDg.verticalD","KSDg.assoc","KSDg.gradeSign","KSDg.action","KSDg.signedGrade","KSDg.expanded","KSDg.fromZero","KSDg.fromZ","KSDg.intoZero","KSDg.intoZ","KSDg.adjoinZero","KSDg.adjoinZ","KSDg.backZero","KSDg.backZ","KSDg.beginning","KSDg.crossing","KSDg.ending","KSDg.actualStart","KSDg.actualMiddle","KSDg.actualEnd","KSDg.forward","KSDg.turnStart","KSDg.turnMiddle","KSDg.turnEnd","KSDg.backward","KSDg.all","KSDg.neg","KSDg.graded","KSDg.compose","KSDg.homD","KSDg.full","KSDg.first","KSDg.last","KSDg.stream","KSDg.atStart","KSDg.atMiddle","KSDg.atEnd","KSDg.left","KSDg.right","KSDg.tested"]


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


CHECKS = {"PATHS-UNARY.txt":75,"PATHS-ARROW.txt":67,"PATHS-SINGLE.txt":112,"PATHS-RECEIPT.txt":63,"PATHS-COB.txt":30,"PATHS-TURN.txt":44,"PATHS-OPERATOR.txt":53,"PATHS-CELL.txt":47,"PATHS-DG.txt":53}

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
    ap.add_argument('--cover',type=Path,default=ROOT.parent/'KSCover')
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
        cover = set(["KSFullAmbientStep","KSFullAmbientRetract","KSFullAmbientBase","KSFullAmbientDetect","KSFullAmbientHol","KSFullAmbientProjection","KSFullAmbientDual","KSFullAmbientSides","KSFullAmbientPlaces","KSFullAmbientSector","KSFullAmbientScenes","KSFullAmbientCoupling","KSFullDeckEntire","KSFullDeckNormal","KSFullDeckKernel","KSFullDeckMaps","KSFullDeckSections","KSFullDeckShift","KSFullDeckAction","KSFullDeckSimplices","KSFullDeckNerve","KSFullDeckClass","KSFullDeckSlot","KSFullDeckReverse","KSFullDeckSystem","KSFullDeckMatrix","KSFullDeckFrame","KSFullDeckActive","KSFullDeckRoute","KSFullDeckRestriction","KSFullDeckGlobal","KSFullDeckOrbit","KSFullDeckTangent","KSFullDeckEndpoints","KSFullReframeLift","KSFullReframePush","KSFullReframeRead","KSFullReframeField","KSFullReframeRows","KSFullReframeWitnesses","KSFullReframeCommon","KSFullReframeReduction","KSFullReframeComparison","KSFullLinkRelations","KSFullLinkCore","KSFullPlaneShifts","KSFullPlaneLattice","KSFullPlaneCells","KSFullPlaneNerve","KSFullPlaneCompare","KSFullPlaneActions","KSFullPlaneTotal","KSFullPlaneReturn","KSFullPlaneEquality","KSFullPlaneLift","KSFullPlaneRecenter","KSFullPlaneEquations","KSFullPlaneExtension","KSFullPlaneMarked","KSFullPlaneFibres","KSFullPlaneActual","KSFullPlaneEight","KSFullPlaneBridge","KSFullPlaneComparison","KSFullPlaneConnections","KSFullPlaneQuotient","KSFullPlaneEndpoint"])
        direct = {}
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder = (args.nine if name.startswith('Nine') else args.packet if name in packet else
                      args.spectral if name in spectral else args.motion if name in motion else args.energy if name in energy else args.torus if name in torus else args.theta if name in theta else args.sigma if name in sigma else args.outer if name in outer else args.height if name in height else args.tower if name in tower else args.tag if name in tag else args.local if name in local else args.joint if name in joint else args.cover if name in cover else ROOT)
            body=(folder/rel).read_bytes()
            direct[name]={n for n in re.findall(r'^import ([\w.]+)\s*$',body.decode('utf-8-sig'),re.M)
                          if n in MODULES}
            assert direct[name] <= direct.keys() - {name}, (name,direct[name])
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='KSFullCupAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        for file,count in CHECKS.items():
            print(file,flush=True)
            inspect_paths(dest,env,lean,file,count)
        print('Complete proof path audit PASS:',sum(CHECKS.values()),flush=True)
        active=set()
        remain=['KSFullCupAudit']
        while remain:
            key=remain.pop()
            if key in active:
                continue
            active.add(key)
            remain.extend(direct[key])
        assert active==set(MODULES),active^set(MODULES)
        print('Local import closure PASS:',len(active),'modules',flush=True)
        print('leanchecker --fresh KSFullCupAudit',flush=True)
        print(run([checker,'--verbose','--fresh','KSFullCupAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
