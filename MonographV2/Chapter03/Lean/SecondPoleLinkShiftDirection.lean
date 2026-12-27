import SecondPoleLinkShiftPivot
import SecondPoleLinkShiftResidue

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

theorem disp_pivot_excluded (w : Fin 31→E) (hw : AlgebraicIndependent ℚ w)
    (ho : Odd (Module.finrank ↥(generated w) E)) (t : E) :
    w 21*90≠(w 23)^2*t^2+(90*w 19-2*w 25*w 23)*t+(w 25)^2 := by
  intro h
  let u := dispAway w 21
  let φ := (generated (away w 21)).val
  have e19 : φ (u 19)=w 19 := rfl
  have e23 : φ (u 23)=w 23 := rfl
  have e25 : φ (u 25)=w 25 := rfl
  have h23 : u 23≠0 := by
    intro he
    rw [he,map_zero] at e23
    exact hw.ne_zero 23 e23.symm
  apply (Nat.not_even_iff_odd.mpr ho)
  refine terminal_quadratic_even hw 21 ((u 23)^2) (90*u 19-2*u 25*u 23) ((u 25)^2) 90
    (pow_ne_zero _ h23) (by norm_num) t ?_
  change w 21*φ 90=φ ((u 23)^2)*t^2+φ (90*u 19-2*u 25*u 23)*t+φ ((u 25)^2)
  simpa only [map_mul,map_ofNat,map_sub,map_pow,e19,e23,e25] using h

/-- Normalize by V itself. This turns the direction exclusion into
a quadratic with the independent constant A0 rather than a rational
function of the direction ratio. -/
theorem disp_direction_scalar (A B C D n a l : E)
    (hk : n*C+120*D≠0)
    (hq : ∀ t, A*90≠(n*C+120*D)^2*t^2+
      (90*(n*A+120*B)-2*C*(n*C+120*D))*t+C^2)
    (h : 3*(-120*a+n*l)*(A*a+B*l)+4*(C*a+D*l)^2=0) :
    a=0 ∧ l=0 := by
  let v := -120*a+n*l
  by_cases hv : v=0
  · change 3*v*(A*a+B*l)+4*(C*a+D*l)^2=0 at h
    rw [hv,mul_zero,zero_mul,zero_add] at h
    have he := (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp
      ((mul_eq_zero.mp h).resolve_left (by norm_num))
    change -120*a+n*l=0 at hv
    have hl : l=0 := by
      apply (mul_eq_zero.mp (show (n*C+120*D)*l=0 by
        linear_combination 120*he + C*hv)).resolve_left hk
    refine ⟨?_,hl⟩
    rw [hl,mul_zero,add_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by norm_num)
  exfalso
  let u := l/v
  have hu : l=u*v := (div_mul_cancel₀ l hv).symm
  apply hq u
  apply mul_right_cancel₀ (pow_ne_zero 2 hv)
  have he : 90*v*(-A*v+(n*A+120*B)*l)+(-C*v+(n*C+120*D)*l)^2=0 := by
    unfold v
    linear_combination 3600*h
  rw [hu] at he
  linear_combination -he

theorem disp_direction_zero (z : Fin 31→E) (hz : AlgebraicIndependent ℚ z)
    (ho : Odd (Module.finrank ↥(generated z) E)) (a l : E)
    (h : 3*(-120*a+z 27*l)*(dispA0 z*a+dispB0 z*l)+4*(dispA1 z*a+dispB1 z*l)^2=0) :
    a=0 ∧ l=0 := by
  obtain ⟨hw,how⟩ := disp_pivot_labels z hz ho
  have k : z 27*dispA1 z+120*dispB1 z≠0 := hw.ne_zero 23
  have m := disp_pivot_excluded (dispPivot z) hw how
  rw [show dispPivot z 19=z 27*dispA0 z+120*dispB0 z from rfl,
    show dispPivot z 21=dispA0 z from rfl,
    show dispPivot z 23=z 27*dispA1 z+120*dispB1 z from rfl,
    show dispPivot z 25=dispA1 z from rfl] at m
  exact disp_direction_scalar (dispA0 z) (dispB0 z) (dispA1 z) (dispB1 z) (z 27) a l k m h

#print axioms disp_pivot_excluded
#print axioms disp_direction_scalar
#print axioms disp_direction_zero
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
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


def secondShiftLabels (q : SecondActualPrime) :=
  shiftLabels (secondY q) (takeResidue (primeToField (secondIdeal q)) secondOriginalEvenRow.d)

theorem second_shift_labels (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q))
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    AlgebraicIndependent ℚ (secondShiftLabels q) ∧
      Odd (Module.finrank ↥(generated (secondShiftLabels q)) (secondK q)) := by
  obtain ⟨hy,hdeg⟩ := physicalLabels_degree (A:=C₂) (secondIdeal q)
  change AlgebraicIndependent ℚ (secondY q) at hy
  change secondInertia q = Module.finrank ↥(generated (secondY q)) (secondK q) at hdeg
  rw [hdeg] at ho
  exact shift_cubic_labels (secondY q) hy ho _ (second_shift_cubic_residue q hq ha hd hf hs)

#print axioms secondShiftLabels
#print axioms second_shift_labels

end
end MultiplicationBudget.BReflection.Semilinear

