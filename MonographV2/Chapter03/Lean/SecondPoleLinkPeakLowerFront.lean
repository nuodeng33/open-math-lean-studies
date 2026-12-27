import SecondPoleLinkPeakLowerRead
import SecondPoleLinkPeakExtraPolynomial
import SecondPoleLinkPeakUpperSource
import SecondPoleLinkPeakUpperSecond
import SecondPoleLinkPeakExtraRemainders
import SecondPoleLinkPeakWideRead

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 280000
set_option maxRecDepth 20000
variable {K : Type} [Field K]

theorem relation {S : K≃+*K} {Y T : (DualNumber K)[X]}
    (hy : Centered (R:=DualNumber K) Y 32) {w : RowInput (DualNumber K)} (ht : SectionOK (R:=DualNumber K) Y w T)
    (hY : (secondDualGrade S).Good Y) (hT : (secondDualGrade S).Good T) :
    Relation (read Y) (read T) (read (Y/ₘT)) (read (Y%ₘT)) := by
  let g := secondDualGrade S
  let A := Y/ₘT
  let R := Y%ₘT
  let y := read Y
  let t := read T
  let q := read A
  let o := read R
  have tc := ht.cent
  have ac : Centered A 20 := div_centered hy tc (by decide) (by decide)
  have grad : g.Good A := (g.good_div_mod Y T hY hT tc.monic (by rw [tc.degree])).1
  have rb : R.natDegree<12 := rem_bound tc.monic tc.degree (by decide)
  have h : Y=R+T*A := (modByMonic_add_div _ _).symm
  have step (k : ℕ) (up : k≤32) :
      y k=(if k<12 then o k else 0)+convolution t q 12 20 k := by
    rw [←product hT grad tc.degree.le ac.degree.le k up,show y k=pick k (Y.coeff k) from rfl,
      h,coeff_add,map_add]
    split
    · rfl
    rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree<k),map_zero]
    rfl
  have q20 : q 20=1 := by unfold q Window.read;rw [ac.top];rfl
  have q19 : q 19=0 := by unfold q Window.read;rw [show A.coeff 19=0 from ac.prev (by decide),map_zero]
  have t12 : t 12=1 := by unfold t Window.read;rw [tc.top];rfl
  have t11 : t 11=0 := by unfold t Window.read;rw [show T.coeff 11=0 from tc.prev (by decide),map_zero]
  have t4 : t 4=0 := by unfold t Window.read;rw [ht.z4,map_zero]
  have t0 : t 0=0 := by unfold t Window.read;rw [ht.z0,map_zero]
  change Relation y t q o
  exact read_convolution y t q o step q20 q19 t12 t11 t4 t0

#print axioms relation
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 280000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

namespace SecondWide
variable {q : SecondActualPrime} (d : SecondWide q)

theorem rate (h : d.Valid) (m : secondSixBand q) :
    let v := secondV q
    Front.Rate (v d.μ) (v d.A) (v d.B) (v secondOriginalEvenRow.f) := by
  let z := secondOriginalEvenRow
  let v := secondV q
  change SixthMiddle v z.a z.d z.f z.t z.c z.s at m
  obtain ⟨u,_,_,_,_,_,_,_,sm,_,mx,_,f,_,_,_,_,_,_,_,bb,_⟩ := h
  refine ⟨pos_of_ne_zero ((_root_.map_ne_zero v).mpr u),m.high.1,sm,f,?_,bb⟩
  rw [←map_mul]
  exact (le_max_right _ _).trans mx.ge

theorem inputs (h : d.Valid) (m : secondSixBand q) :
    let v := secondV q
    let F := v secondOriginalEvenRow.f
    let C := Front.cost (v d.μ) (v d.B) F
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    Front.Inputs v F C secondUpperRaw (Window.read Y) (Window.read T)
      (Window.read (vOf Y T)) (Window.read (wOf Y T))
      (Window.read (pOf Y T)) (Window.read (lOf Y T)) := by
  let z := secondOriginalEvenRow
  let v := secondV q
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  have H := d.rate h m
  change SixthMiddle v z.a z.d z.f z.t z.c z.s at m
  have ht : SectionOK Y secondOriginalDualRow T := sectionT_ok second_upper_grade.1 _
  refine Front.build_inputs H (d.upper_bounds h) second_upper_source ?_ ?_ m.high.2.2 rfl
  · intro j hj
    let k : Fin 31 := ⟨j,by omega⟩
    have s : Y.coeff j=secondDualTargetLabels secondOriginalTargetLabels k := by
      change Y.coeff k.val=_
      simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
        NormalB.series_get,show ¬k.val=32 by omega,ite_false,zero_add]
    have r : Window.read Y j=secondOriginalTargetLabels k := by
      rw [Window.read,s]
      change (if k.val%2=0 then _ else _)=_
      unfold secondDualTargetLabels
      by_cases heq : k.val%2=0 <;> simp [heq]
    rw [r,secondV,secondAdic_target_exact]
    exact pow_le_one₀ zero_le (secondAdic_trueParam_small q).le
  rw [Window.read,ht.a]
  exact m.high.2.1

theorem remainders (h : d.Valid) (m : secondSixBand q) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let O := Window.read (Y%ₘT)
    let A := v d.A
    let B := v d.B
    SecondPole.Upper.Decays v d.μ 4 (A*B) (O 11-1/216*secondTrueY 29*z.f^3) ∧
    SecondPole.Upper.Decays v d.μ 5 A (O 10) ∧ SecondPole.Upper.Decays v d.μ 5 B (O 9) ∧
    SecondPole.Upper.Decays v d.μ 5 (A*B) (O 7) ∧ SecondPole.Upper.Decays v d.μ 6 A (O 6) ∧
    SecondPole.Upper.Decays v d.μ 6 B (O 5) ∧ SecondPole.Upper.Decays v d.μ 6 (A*B) (O 3) := by
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht := sectionT_ok hy secondOriginalDualRow
  have rel := Front.relation hy ht hY hT
  have res := Front.quotient_errors (μ:=d.μ) (A:=secondV q d.A) (B:=secondV q d.B)
    (d.inputs h m) rel (d.rate h m)
  exact res

#print axioms rate
#print axioms inputs
#print axioms remainders
end SecondWide

end
end MultiplicationBudget.BReflection.Semilinear
