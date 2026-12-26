import SixBoxAffineGeneric
import SixQOriginalGraphConsumer
open Polynomial MultiplicationBudget
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

def sixQRestIndex (j:Fin 26):Fin 24 :=
  if h:j.val<24 then ⟨if j.val=2 then 1 else j.val,by split <;> omega⟩ else 0
def sixQALo (b:Fin 10):ℝ := ((sixOuterRectangles.getD b.val (0,0,0,0,0)).2.1:ℝ)/(9*256)
def sixQAHi (b:Fin 10):ℝ := ((sixOuterRectangles.getD b.val (0,0,0,0,0)).2.2.1:ℝ)/(9*256)
def sixQPLo (b:Fin 10):ℝ := ((sixOuterRectangles.getD b.val (0,0,0,0,0)).2.2.2.1:ℝ)*21/(250*256)
def sixQPHi (b:Fin 10):ℝ := ((sixOuterRectangles.getD b.val (0,0,0,0,0)).2.2.2.2:ℝ)*21/(250*256)

def sixQRaw (x:Fin 31→ℝ) (s:ℝ) (j:Fin 26):ℝ :=
  let u:=sixCenteredInput x
  let c:=u 30/16
  let γ:=u 29
  let a:=sixSourceShiftSlots u c γ
  let d:=Real.sqrt |a 25|
  let T:=sixOuterScale (a 27) d s
  if j.val=0 then |a 27|/d else if j.val=1 then a 28/d^2 else
  if j.val=24 then γ^2*T^3 else if j.val=25 then -c*γ^2*T^4 else
    a (sixOuterSlot (sixQRestIndex j))*T^sixShiftWeight (sixOuterSlot (sixQRestIndex j)).val

theorem sixQRaw_continuous (x:Fin 31→ℝ) (d:SixBoxAffine) (j:Fin 26):
    Continuous (fun v:Fin 38→ℝ=>sixQRaw x (d.input v 11) j):=by
  unfold sixQRaw
  dsimp only
  split
  · exact continuous_const
  · split
    · exact continuous_const
    · have hT:Continuous (fun v:Fin 38→ℝ=>sixOuterScale
          (sixSourceShiftSlots (sixCenteredInput x) (sixCenteredInput x 30/16) (sixCenteredInput x 29) 27)
          (Real.sqrt |sixSourceShiftSlots (sixCenteredInput x) (sixCenteredInput x 30/16)
            (sixCenteredInput x 29) 25|) (d.input v 11)):=by
        unfold sixOuterScale
        split
        · exact (d.input_continuous 11).div_const _
        · exact ((d.input_continuous 11).div_const _).neg
      split
      · exact continuous_const.mul (hT.pow 3)
      · split
        · exact continuous_const.mul (hT.pow 4)
        · exact continuous_const.mul (hT.pow (sixShiftWeight (sixOuterSlot (sixQRestIndex j)).val))

def sixQRestH (j:Fin 26):ℝ :=
  (sixShiftBound (sixOuterSlot (sixQRestIndex j)).val (57^2):ℝ)
def sixQRestW (j:Fin 26):ℕ := sixShiftWeight (sixOuterSlot (sixQRestIndex j)).val

/-- Original ten q boxes use two signed rectangle coordinates,
22 shifted polynomial exterior rows, and the two original product
parameters tau/kappa. No approximate sample coverage. -/
theorem sixQRaw_bound (x:Fin 31→ℝ) (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=Real.sqrt |sixSourceQ (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57)
    (d:SixBoxAffine) (b:Fin 10) (sig:ℤ) (s S:ℝ)
    (hs:0<s) (hS:s≤S)
    (hrect: let u:=sixCenteredInput x
      let a:=sixSourceShiftSlots u (u 30/16) (u 29)
      let dd:=Real.sqrt |a 25|
      sixOuterContains b sig (|a 27|/dd) (a 28/dd^2))
    (hA:d.extCenter 0-d.extRadius 0≤sixQALo b ∧
      sixQAHi b≤d.extCenter 0+d.extRadius 0)
    (hP:d.extCenter 1-d.extRadius 1≤sixQPLo b ∧
      sixQPHi b≤d.extCenter 1+d.extRadius 1)
    (hRest:∀ j:Fin 26,2≤j.val→j.val<24→d.extCenter j=0 ∧
      d.extRadius j=sixQRestH j*(S/57)^sixQRestW j)
    (hτ:d.extCenter 24=0 ∧ d.extRadius 24=(S/57)^3)
    (hκ:d.extCenter 25=0 ∧ d.extRadius 25=((68/5:ℝ)/16)*(S/57)^4)
    (j:Fin 26):|sixQRaw x s j-d.extCenter j|≤d.extRadius j:=by
  obtain ⟨hrows,hτb,hκb⟩:=sixSource_q_required_bounds x hg hdom s S hs hS
  by_cases h0:j.val=0
  · have hj:j=0:=Fin.ext h0
    subst j
    unfold sixQRaw
    dsimp only
    rw [ite_eq_left h0]
    obtain ⟨_,hl,hu,_,_⟩:=hrect
    change sixQALo b≤_ at hl
    change _≤sixQAHi b at hu
    apply abs_le.mpr
    constructor <;> linarith [hA.1,hA.2,hl,hu]
  · by_cases h1:j.val=1
    · have hj:j=1:=Fin.ext h1
      subst j
      unfold sixQRaw
      dsimp only
      rw [ite_eq_right h0,ite_eq_left h1]
      obtain ⟨_,_,_,hl,hu⟩:=hrect
      change sixQPLo b≤_ at hl
      change _≤sixQPHi b at hu
      apply abs_le.mpr
      constructor <;> linarith [hP.1,hP.2,hl,hu]
    · by_cases h24:j.val=24
      · have hj:j=24:=Fin.ext h24
        subst j
        unfold sixQRaw
        dsimp only
        rw [ite_eq_right h0,ite_eq_right h1,ite_eq_left h24,hτ.1,sub_zero,hτ.2]
        exact hτb
      · by_cases h25:j.val=25
        · have hj:j=25:=Fin.ext h25
          subst j
          unfold sixQRaw
          dsimp only
          rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right h24,ite_eq_left h25,hκ.1,sub_zero,hκ.2]
          exact hκb
        · obtain ⟨hc,hr⟩:=hRest j (by omega) (by omega)
          unfold sixQRaw
          dsimp only
          rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right h24,ite_eq_right h25,hc,sub_zero,hr]
          exact hrows (sixQRestIndex j)

#print axioms sixQRaw_continuous
#print axioms sixQRaw_bound
end
end ChapterSixVolume
