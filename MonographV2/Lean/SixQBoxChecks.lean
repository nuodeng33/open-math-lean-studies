import SixQGenericChart
open Polynomial MultiplicationBudget
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

def sixQScaleN : Array ℤ :=
  #[63954221,61282309,64081932,57986984,67259709,60168120,52547622,47798602,54296312,49198414]
def sixQScaleQ (b:Fin 10):ℚ:=(sixQScaleN.getD b.val 0:ℚ)/10^9
def sixQBoxSign (b:Fin 10):ℤ:=(sixOuterRectangles.getD b.val (0,0,0,0,0)).1
def sixQALoQ (b:Fin 10):ℚ:=((sixOuterRectangles.getD b.val (0,0,0,0,0)).2.1:ℚ)/(9*256)
def sixQAHiQ (b:Fin 10):ℚ:=((sixOuterRectangles.getD b.val (0,0,0,0,0)).2.2.1:ℚ)/(9*256)
def sixQPLoQ (b:Fin 10):ℚ:=((sixOuterRectangles.getD b.val (0,0,0,0,0)).2.2.2.1:ℚ)*21/(250*256)
def sixQPHiQ (b:Fin 10):ℚ:=((sixOuterRectangles.getD b.val (0,0,0,0,0)).2.2.2.2:ℚ)*21/(250*256)
def sixQRestHQ (j:Fin 26):ℚ:=sixShiftBound (sixOuterSlot (sixQRestIndex j)).val (57^2)

structure SixQBoxChecks (d:SixBoxAffine)(b:Fin 10):Prop where
  den:d.den≠0
  inv:∀ i j:Fin 12,(∑ k,d.Bint i k*d.Cint k j)%1009=if i=j then 1 else 0
  extShape:∀ j:Fin 26,∀ k:Fin 38,k.val≠j.val→d.aQ (12+j.val) k.val=0
  extPos:∀ j:Fin 26,0<d.aQ (12+j.val) j.val
  radPos:∀ i:Fin 12,0<d.rQ i
  guard:0<d.cQ 11-d.widthQ 11 ∧ d.cQ 11+d.widthQ 11<sixQScaleQ b
  aRect:d.cQ 12-d.aQ 12 0≤sixQALoQ b ∧ sixQAHiQ b≤d.cQ 12+d.aQ 12 0
  pRect:d.cQ 13-d.aQ 13 1≤sixQPLoQ b ∧ sixQPHiQ b≤d.cQ 13+d.aQ 13 1
  rest:∀ j:Fin 26,2≤j.val→j.val<24→d.cQ (12+j.val)=0 ∧
    d.aQ (12+j.val) j.val=sixQRestHQ j*(sixQScaleQ b/57)^sixQRestW j
  tau:d.cQ 36=0 ∧ d.aQ 36 24=(sixQScaleQ b/57)^3
  kap:d.cQ 37=0 ∧ d.aQ 37 25=((68/5:ℚ)/16)*(sixQScaleQ b/57)^4

theorem sixQ_checked_chart (d:SixBoxAffine)(b:Fin 10)(hc:SixQBoxChecks d b)
    (x:Fin 31→ℝ)(sig:ℤ)(hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=Real.sqrt |sixSourceQ (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57)
    (hsig:sig= -1∨sig=1)
    (hrect:let u:=sixCenteredInput x
      let a:=sixSourceShiftSlots u (u 30/16) (u 29)
      let dd:=Real.sqrt |a 25|
      a 25=(sig:ℝ)*dd^2 ∧ sixOuterContains b sig (|a 27|/dd) (a 28/dd^2))
    (hm:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(d.Breal.mulVec (fun j=>evalGraphReal (sixQFamilyOps (sixQBoxSign b)) (d.input v)
        (sixQFamilyEnds (sixQBoxSign b))[j.val]!)) i-
        (d.rQ i:ℝ)*rightPart (m:=26) (n:=12) v i|<(d.rQ i:ℝ)):
    Computes (inputs ℝ) 6 (centeredPoly 32 x):=by
  have hse:sig=sixQBoxSign b:=hrect.2.1
  have hguard(v:Fin 38→ℝ)(hv:∀ j,|v j|≤1):0<d.input v 11 ∧ d.input v 11≤(sixQScaleQ b:ℝ):=by
    obtain ⟨h1,h2⟩:=d.input_guard 11 0 (sixQScaleQ b) hc.guard.1 hc.guard.2 v hv
    exact ⟨by simpa using h1,h2.le⟩
  have hpos(j:Fin 26):0<d.extRadius j:=by
    change 0<(d.aQ (12+j.val) j.val:ℝ)
    exact_mod_cast hc.extPos j
  have hp(i:Fin 12):0<(d.rQ i:ℝ):=by exact_mod_cast hc.radPos i
  have hA:d.extCenter 0-d.extRadius 0≤sixQALo b ∧ sixQAHi b≤d.extCenter 0+d.extRadius 0:=by
    obtain ⟨h1,h2⟩:=hc.aRect
    have h1':((d.cQ 12-d.aQ 12 0:ℚ):ℝ)≤(sixQALoQ b:ℝ):=by exact_mod_cast h1
    have h2':(sixQAHiQ b:ℝ)≤((d.cQ 12+d.aQ 12 0:ℚ):ℝ):=by exact_mod_cast h2
    constructor
    · simpa [sixQALoQ,sixQALo,SixBoxAffine.extCenter,SixBoxAffine.extRadius] using h1'
    · simpa [sixQAHiQ,sixQAHi,SixBoxAffine.extCenter,SixBoxAffine.extRadius] using h2'
  have hP:d.extCenter 1-d.extRadius 1≤sixQPLo b ∧ sixQPHi b≤d.extCenter 1+d.extRadius 1:=by
    obtain ⟨h1,h2⟩:=hc.pRect
    have h1':((d.cQ 13-d.aQ 13 1:ℚ):ℝ)≤(sixQPLoQ b:ℝ):=by exact_mod_cast h1
    have h2':(sixQPHiQ b:ℝ)≤((d.cQ 13+d.aQ 13 1:ℚ):ℝ):=by exact_mod_cast h2
    constructor
    · simpa [sixQPLoQ,sixQPLo,SixBoxAffine.extCenter,SixBoxAffine.extRadius] using h1'
    · simpa [sixQPHiQ,sixQPHi,SixBoxAffine.extCenter,SixBoxAffine.extRadius] using h2'
  have hRest(j:Fin 26)(hj:2≤j.val)(hj':j.val<24):d.extCenter j=0 ∧
      d.extRadius j=sixQRestH j*((sixQScaleQ b:ℝ)/57)^sixQRestW j:=by
    obtain ⟨h1,h2⟩:=hc.rest j hj hj'
    constructor
    · change (d.cQ (12+j.val):ℝ)=0
      exact_mod_cast h1
    · have hh:=congrArg (fun q:ℚ=>(q:ℝ)) h2
      push_cast at hh
      exact hh
  have hτ:d.extCenter 24=0 ∧ d.extRadius 24=((sixQScaleQ b:ℝ)/57)^3:=by
    constructor
    · change (d.cQ 36:ℝ)=0
      exact_mod_cast hc.tau.1
    · have hh:=congrArg (fun q:ℚ=>(q:ℝ)) hc.tau.2
      push_cast at hh
      exact hh
  have hκ:d.extCenter 25=0 ∧ d.extRadius 25=((68/5:ℝ)/16)*((sixQScaleQ b:ℝ)/57)^4:=by
    constructor
    · change (d.cQ 37:ℝ)=0
      exact_mod_cast hc.kap.1
    · have hh:=congrArg (fun q:ℚ=>(q:ℝ)) hc.kap.2
      push_cast at hh
      exact hh
  exact sixQ_box_from_affine d b x sig (sixQScaleQ b:ℝ) hg hdom hsig hrect hguard hc.extShape hpos
    hc.den hc.inv hp hA hP hRest hτ hκ (by rw [hse];exact hm)

#print axioms sixQ_checked_chart
end
end ChapterSixVolume
