import SecondPoleLinkShiftProject
import SecondPoleLinkShiftDirection
import SecondPoleLinkShiftUnits
import SecondPoleLinkShift

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftColor1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftColor2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftColor3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftColor4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftColor5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftColor6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftColor7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftColor8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftColor9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_shift_zero_iff (q : SecondActualPrime) (a : PencilSource) (ha : secondV q a≤1) :
    takeResidue (primeToField (secondIdeal q)) a=0 ↔ secondV q a<1 := by
  let v := secondV q
  let i := primeToField (secondIdeal q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨u,rfl⟩ := (hv a).mpr ha
  rw [take_from i hi]
  exact ⟨fun h => ha.eq_or_lt.resolve_left (fun he =>
    (residue_unit v i hi hv u).mpr he h),strict_zero v i hi hv u⟩

theorem second_dispersed_label {K : Type} [Field K] (A B : K) (z : Fin 31→K) (k : Fin 31) :
    dispCoord A B k.val (secondDualTargetLabels z k)=z k/A^(dst₂ k%2)/B^(k.val%2) := by
  have hh : k.val%4=0 ∨ k.val%4=1 ∨ k.val%4=2 ∨ k.val%4=3 := by omega
  rcases hh with e|e|e|e
  · have d : dst₂ k%2=0 := by unfold dst₂;omega
    have b : k.val%2=0 := by omega
    have p : secondDualTargetLabels z k=(⟨z k,0⟩ : DualNumber K) :=
      ite_eq_left b
    simp [p,dispCoord,e,d,b]
  · have d : dst₂ k%2=0 := by unfold dst₂;omega
    have b : k.val%2=1 := by omega
    have p : secondDualTargetLabels z k=(⟨0,z k⟩ : DualNumber K) :=
      ite_eq_right (show k.val%2≠0 by omega)
    simp [p,dispCoord,e,d,b]
  · have d : dst₂ k%2=1 := by unfold dst₂;omega
    have b : k.val%2=0 := by omega
    have p : secondDualTargetLabels z k=(⟨z k,0⟩ : DualNumber K) :=
      ite_eq_left b
    simp [p,dispCoord,e,d,b]
  · have d : dst₂ k%2=1 := by unfold dst₂;omega
    have b : k.val%2=1 := by omega
    have p : secondDualTargetLabels z k=(⟨0,z k⟩ : DualNumber K) :=
      ite_eq_right (show k.val%2≠0 by omega)
    simp [p,dispCoord,e,d,b]

#print axioms second_dispersed_label

theorem second_shift_chart_target (q : SecondActualPrime) (A : PencilSource)
    (ha : A≠0) (hp : secondV q trueParam≤secondV q A) (k : Fin 31) :
    let r := takeResidue (primeToField (secondIdeal q))
    let y := r (dispCoord A ratio29 k.val (secondDualTargetLabels secondOriginalTargetLabels k))
    let z := secondY q
    y=(r (trueParam/A))^(dst₂ k%2)*z k/(shiftRatio z)^(k.val%2) := by
  let v := secondV q
  let i := primeToField (secondIdeal q)
  let r := takeResidue i
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have hA := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr ha)
  have hp' : v (trueParam/A)≤1 := by rw [map_div₀];exact (div_le_one₀ hA).mpr hp
  have hy : v (secondTrueY k)≤1 := (secondAdic_trueLabels_unit q k).le
  have hB : v ratio29=1 := ratio29_unit q
  obtain ⟨hr,hρ⟩ := second_take_29 q
  have hb : r ratio29≠0 := fun h => hρ (hr.symm.trans h)
  have h : secondOriginalTargetLabels k=secondTrueY k*trueParam^(dst₂ k%2) := rfl
  have hh : k.val%4=0 ∨ k.val%4=1 ∨ k.val%4=2 ∨ k.val%4=3 := by omega
  have ht : v (trueParam/A*secondTrueY k)≤1 := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le hp').trans hy
  have he : secondTrueY k*trueParam/A=trueParam/A*secondTrueY k := by ring
  refine (congrArg r (second_dispersed_label A ratio29 secondOriginalTargetLabels k)).trans ?_
  change takeResidue i (secondOriginalTargetLabels k/A^(dst₂ k%2)/ratio29^(k.val%2))=
    takeResidue i (trueParam/A)^(dst₂ k%2)*secondY q k/(shiftRatio (secondY q))^(k.val%2)
  rcases hh with h'|h'|h'|h'
  · have h₀ : dst₂ k%2=0 := by unfold dst₂;omega
    have h₁ : k.val%2=0 := by omega
    simp only [h,h₀,h₁,pow_zero,mul_one,one_mul,div_one]
    exact second_residue_ground q k
  · have h₀ : dst₂ k%2=0 := by unfold dst₂;omega
    have h₁ : k.val%2=1 := by omega
    simp only [h,h₀,h₁,pow_zero,pow_one,mul_one,one_mul,div_one]
    rw [take_divisor v i hi hv hy hB hb,second_residue_ground,hr]
  · have h₀ : dst₂ k%2=1 := by unfold dst₂;omega
    have h₁ : k.val%2=0 := by omega
    simp only [h,h₀,h₁,pow_one,pow_zero,div_one]
    rw [he,take_mul v i hi hv _ _ hp' hy,second_residue_ground]
  have h₀ : dst₂ k%2=1 := by unfold dst₂;omega
  have h₁ : k.val%2=1 := by omega
  simp only [h,h₀,h₁,pow_one]
  rw [he,take_divisor v i hi hv ht hB hb,take_mul v i hi hv _ _ hp' hy,second_residue_ground,hr]

#print axioms second_shift_zero_iff
#print axioms second_shift_chart_target



theorem second_shift_chart_form (q : SecondActualPrime) (A : PencilSource)
    (ha0 : A≠0) (hp : secondV q trueParam≤secondV q A)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hf : secondV q secondOriginalEvenRow.f<secondV q A)
    (hβ : secondV q (shiftb/ratio29+1)<1)
    (hg : secondV q secondOriginalOddRow.g<1) :
    let v := secondV q
    let r := takeResidue (primeToField (secondIdeal q))
    let m := secondShiftChart q A ratio29
    let l := r (trueParam/A)
    DispTop m (secondShiftLabels q) (m 0) l ∧
      (m 0=0 → l=0 → v secondOriginalEvenRow.a<v A ∧ v trueParam<v A) := by
  let v := secondV q
  let i := primeToField (secondIdeal q)
  let r := takeResidue i
  let m := secondShiftChart q A ratio29
  let l := r (trueParam/A)
  let u := secondOriginalOddRow
  let w := secondOriginalEvenRow
  let z := secondY q
  let ρ := shiftRatio z
  let y : Fin 31→secondK q := fun k =>
    r (dispCoord A ratio29 k.val (secondDualTargetLabels secondOriginalTargetLabels k))
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have hA := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr ha0)
  have hy (k : Fin 31) : y k=l^(dst₂ k%2)*z k/ρ^(k.val%2) :=
    second_shift_chart_target q A ha0 hp k
  have hρ : v ratio29=1 := ratio29_unit q
  have hρ' := (_root_.map_ne_zero v).mp (show v ratio29≠0 by rw [hρ];exact one_ne_zero)
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have hB : u.b=shiftb+9*ratio29 := by
    rw [shiftb_physical,secondFiniteShiftedB,ratio29,
      show algebraMap ℚ PencilSource (3/8)=3/8 by norm_num]
    change u.b=u.b-3/8*secondOriginalTargetLabels 29+9*(secondOriginalTargetLabels 29/24)
    ring
  have hb : r (u.b/ratio29)=8 := by
    have h : u.b/ratio29-8=shiftb/ratio29+1 := by
      rw [hB]
      field_simp
      ring
    exact (take_gap v i hi hv h8.le (by rw [h];exact hβ)).trans (take_natural i hi 8)
  have y29 : y 29=24 := by
    rw [hy,show dst₂ (29:Fin 31)%2=0 by decide,show (29:Fin 31).val%2=1 by decide,
      pow_zero,pow_one,one_mul]
    exact (div_eq_iff (second_take_29 q).2).mpr (by unfold z shiftRatio;ring)
  have y30 : y 30=l*z 30 := by
    rw [hy,show dst₂ (30:Fin 31)%2=1 by decide,
      show (30:Fin 31).val%2=0 by decide]
    norm_num
  have y27 : y 27=l*(z 27/ρ) := by
    rw [hy,show dst₂ (27:Fin 31)%2=1 by decide,
      show (27:Fin 31).val%2=1 by decide]
    norm_num
    ring
  have y28 : y 28=z 28 := by
    rw [hy,show dst₂ (28:Fin 31)%2=0 by decide,
      show (28:Fin 31).val%2=0 by decide]
    norm_num
  have y25 : y 25=(z 25/ρ) := by
    rw [hy,show dst₂ (25:Fin 31)%2=0 by decide,
      show (25:Fin 31).val%2=1 by decide]
    norm_num
  have y26 : y 26=l*z 26 := by
    rw [hy,show dst₂ (26:Fin 31)%2=1 by decide,
      show (26:Fin 31).val%2=0 by decide]
    norm_num
  have y23 : y 23=l*(z 23/ρ) := by
    rw [hy,show dst₂ (23:Fin 31)%2=1 by decide,
      show (23:Fin 31).val%2=1 by decide]
    norm_num
    ring
  have y24 : y 24=z 24 := by
    rw [hy,show dst₂ (24:Fin 31)%2=0 by decide,
      show (24:Fin 31).val%2=0 by decide]
    norm_num
  have y22 : y 22=l*z 22 := by
    rw [hy,show dst₂ (22:Fin 31)%2=1 by decide,
      show (22:Fin 31).val%2=0 by decide]
    norm_num
  have y21 : y 21=(z 21/ρ) := by
    rw [hy,show dst₂ (21:Fin 31)%2=0 by decide,
      show (21:Fin 31).val%2=1 by decide]
    norm_num
  have y19 : y 19=l*(z 19/ρ) := by
    rw [hy,show dst₂ (19:Fin 31)%2=1 by decide,
      show (19:Fin 31).val%2=1 by decide]
    norm_num
    ring
  constructor
  · refine ⟨rfl,?_,?_,?_,y30,y29,?_,y28,y25,y26,y23,y24,y22,y21,rfl,y19⟩
    · change r (u.b/ratio29)-algebraMap ℚ (secondK q) (3/8)*y 29= -1
      rw [hb,y29]
      norm_num
    · change r (w.f/A)=0
      exact take_small v i hi hv _ (by rw [map_div₀];exact (div_lt_one₀ hA).mpr hf)
    · change r (u.g/ratio29)=0
      exact take_small v i hi hv _ (by rwa [map_div₀,hρ,div_one])
    change y 27-algebraMap ℚ (secondK q) (7/8)*y 30*y 29=l*(z 27/ρ-21*z 30)
    rw [y27,y30,y29]
    norm_num
    ring
  intro h0 hl
  change r (w.a/A)-algebraMap ℚ (secondK q) (3/8)*y 30=0 at h0
  change l=0 at hl
  rw [y30,hl,zero_mul,mul_zero,sub_zero] at h0
  have aux (a : PencilSource) (h : v a≤v A) (he : r (a/A)=0) : v a<v A := by
    have hi' : v (a/A)≤1 := by rw [map_div₀];exact (div_le_one₀ hA).mpr h
    have h' := (second_shift_zero_iff q (a/A) hi').mp he
    rw [map_div₀] at h'
    exact (div_lt_one₀ hA).mp h'
  exact ⟨aux _ ha h0,aux _ hp hl⟩

#print axioms second_shift_chart_form

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

theorem disp_cancel (x H P Q e : E) (h : H*x^2=6*P+6*x*Q) (he : x*H=2*(Q+e)) :
    3*H*P+4*Q^2=2*e*(e-Q) := by
  linear_combination ((x*H-4*Q+2*e)*he-H*h)/2

variable {D Γ : Type} [CommRing D] [IsLocalRing D] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) (i : D →+* E) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)

include hi hv in
theorem disp_conic_reduction (x H P Q e M : E) (hM : M≠0)
    (h : H*x^2=6*P+6*x*Q) (he : x*H=2*(Q+e))
    (hH : v (H/M)≤1) (hP : v (P/M)≤1) (hQ : v (Q/M)≤1) (hs : v e<v M) :
    let r := takeResidue i
    3*r (H/M)*r (P/M)+4*(r (Q/M))^2=0 := by
  have he' : v (e/M)<1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hM))).mpr hs
  obtain ⟨a,ha⟩ := (hv _).mpr hH
  obtain ⟨b,hb⟩ := (hv _).mpr hP
  obtain ⟨c,hc⟩ := (hv _).mpr hQ
  obtain ⟨d,hd⟩ := (hv _).mpr he'.le
  have hz := strict_zero v i hi hv d (by rwa [hd])
  have hl : 3*a*b+4*c^2=2*d*(d-c) := by
    apply hi
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,ha,hb,hc,hd]
    field_simp
    linear_combination disp_cancel x H P Q e h he
  have hh := congrArg (IsLocalRing.residue D) hl
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,hz,mul_zero,zero_mul] at hh
  dsimp only
  rw [←ha,←hb,←hc,take_from i hi,take_from i hi,take_from i hi]
  exact hh

#print axioms disp_cancel
#print axioms disp_conic_reduction
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftDominance1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftDominance2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftDominance3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftDominance4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftDominance5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftDominance6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftDominance7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftDominance8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftDominance9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


def secondShiftError :=
  3*(actualSecondShiftedA*secondOriginalOddRow.g+secondFiniteShiftedB*secondOriginalEvenRow.f)-shiftJ

theorem second_shift_error :
    secondOriginalEvenRow.x*secondFiniteActualH.snd=2*(secondFiniteActualH1.snd+secondShiftError) := by
  have hy : Centered secondOriginalDualTarget 32 := by
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have h : shiftedSlope secondOriginalDualTarget secondOriginalDualRow=secondFiniteActualJ8 :=
    (actual_second_high_quadratic hy secondOriginalDualRow).2
  unfold secondShiftError shiftJ
  rw [h,secondFinite_actual_J8_scalar]
  ring

theorem second_shift_error_small (q : SecondActualPrime) (A : PencilSource)
    (hp : secondV q trueParam≤secondV q A)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hf : secondV q secondOriginalEvenRow.f<secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤1)
    (hg : secondV q secondOriginalOddRow.g<1)
    (hj : secondV q shiftJ≤secondV q secondOriginalEvenRow.f) :
    secondV q secondShiftError<secondV q (A*ratio29) := by
  let v := secondV q
  have hr : v ratio29=1 := ratio29_unit q
  have hp0 : trueParam≠0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hA := (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hp0)).trans_le hp
  have hu : v (algebraMap ℚ PencilSource (3/8))≤1 := by
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have ha' : v actualSecondShiftedA≤v A := by
    unfold actualSecondShiftedA
    apply v.map_sub_le ha
    rw [map_mul,secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    exact (mul_le_of_le_one_left zero_le hu).trans hp
  have hb' : v secondFiniteShiftedB≤1 := by
    unfold secondFiniteShiftedB
    apply v.map_sub_le hb
    rw [map_mul,secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero,mul_one]
    exact hu
  rw [map_mul,hr,mul_one,secondShiftError]
  apply v.map_sub_lt _ (hj.trans_lt hf)
  rw [map_mul,show v 3=1 from secondAdic_nat_unit q 3 (by decide),one_mul]
  apply v.map_add_lt
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_right ha' zero_le).trans_lt (mul_lt_of_lt_one_right hA hg)
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le hb').trans_lt hf

#print axioms secondShiftError
#print axioms second_shift_error
#print axioms second_shift_error_small


open MF25.ReflectionSixthPacket.RatJet

/-- On the quadratic-pole branch, an earlier occurrence of the high
coordinates would yield a nonzero direction over an odd extension. -/
theorem second_shift_dominance (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q))
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let v := secondV q
    let z := secondOriginalEvenRow
    v z.a≤v z.f ∧ v trueParam≤v z.f := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let y := secondShiftLabels q
  let i := primeToField (secondIdeal q)
  let r := takeResidue i
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  have h₁ : v trueParam≤v A := (le_max_right _ _).trans hA.ge
  have h₂ : v z.a≤v A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  suffices h : v A≤v z.f from ⟨h₂.trans h,h₁.trans h⟩
  by_contra! h
  have hp0 : trueParam≠0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hp := (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hp0)).trans_le h₁
  have ha0 := (_root_.map_ne_zero v).mp hp.ne'
  have hB : v ratio29=1 := ratio29_unit q
  have hb0 := (_root_.map_ne_zero v).mp (show v ratio29≠0 by rw [hB];exact one_ne_zero)
  obtain ⟨ha',hf'⟩ := actualSecondHigh_a_f_small q hq ha hf
  have hA' : v A<1 := hA.trans_lt (max_lt (max_lt ha' hf') (secondAdic_trueParam_small q))
  obtain ⟨_,_,_,hβ,hb,_,_,_,_,hg,_⟩ := second_shift_scales q hq ha hd hf hs
  obtain ⟨_,_,hJ⟩ := second_shift_units q hq ho ha hd hf hs
  have hsmall := second_shift_error_small q A h₁ h₂ h hb hg hJ
  let M := A*ratio29
  let m := secondShiftChart q A ratio29
  let l := r (trueParam/A)
  have hproj := second_shift_high_project q A ratio29 ha0 hb0 hA' h₁ hB.ge h₂
    (hb.trans hB.ge) hd h.le (hg.le.trans hB.ge)
  obtain ⟨hp₀,hr₀⟩ := hproj 0
  obtain ⟨hp₁,hr₁⟩ := hproj 1
  obtain ⟨hp₂,hr₂⟩ := hproj 2
  have hc := disp_conic_reduction v i hi hv z.x secondFiniteActualH.snd secondFiniteActualH0.snd
    secondFiniteActualH1.snd secondShiftError M (mul_ne_zero ha0 hb0)
    secondFiniteActual_high_zero second_shift_error hp₂ hp₀ hp₁ hsmall
  change 3*r (secondShiftHigh 2/M)*r (secondShiftHigh 0/M)+4*(r (secondShiftHigh 1/M))^2=0 at hc
  change r (secondShiftHigh 0/M)=evalR 41 m biProjectedRow0 at hr₀
  change r (secondShiftHigh 1/M)=evalR 41 m biProjectedRow1 at hr₁
  change r (secondShiftHigh 2/M)=evalR 41 m biProjectedRow2 at hr₂
  obtain ⟨hd',hn⟩ := second_shift_chart_form q A ha0 h₁ h₂ h hβ hg
  obtain ⟨h0,h1,h2⟩ := disp_top_form m y (m 0) l hd'
  rw [hr₀,hr₁,hr₂,h0,h1,h2] at hc
  obtain ⟨hy,hodd⟩ := second_shift_labels q hq ho ha hd hf hs
  obtain ⟨hu,hl⟩ := disp_direction_zero y hy hodd (m 0) l hc
  obtain ⟨hz,ht⟩ := hn hu hl
  exact (max_lt (max_lt hz h) ht).ne hA.symm

/-- Uniform bounds for the actual coordinates needed before the
second-order substitution. Both t=0 and a pole of t are included. -/
theorem second_shift_outer_frame (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q))
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let T := max 1 (v z.t)
    T^2<v z.s ∧ v z.s*v z.f=T^2 ∧ v z.a≤v z.f ∧ v trueParam≤v z.f ∧
      v z.x≤1 ∧ v z.u≤1 ∧ v (z.x*z.s)≤v z.f ∧ v u.b≤1 ∧ v u.r≤v z.f ∧
      v z.s*v u.g<T ∧ v u.g<1 ∧ T*v u.g<1 ∧ v z.c<v z.s := by
  obtain ⟨ha',hp⟩ := second_shift_dominance q hq ho ha hd hf hs
  obtain ⟨hsf,hJ,_⟩ := second_shift_units q hq ho ha hd hf hs
  obtain ⟨hc,hr,hr',hβ,hb,ht,_,_,hsg,hg,htg⟩ := second_shift_scales q hq ha hd hf hs
  obtain ⟨hx,hu,hxs⟩ := second_shift_without_t_bound q hf hp ha' hd hg hr'.le hβ hJ
  exact ⟨ht,hsf,ha',hp,hx,hu,hxs,hb,hr.trans (max_le (max_le ha' le_rfl) hp),hsg,hg,htg,hc⟩

#print axioms second_shift_dominance
#print axioms second_shift_outer_frame

end
end MultiplicationBudget.BReflection.Semilinear
