import SecondPoleLinkShiftBounds

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000
variable {K : Type} [Field K]

theorem disp_dual_third (p : ShiftForm (DualNumber K))
    (t c s r f e w₁ w₂ : DualNumber K)
    (ht : t.snd=0) (hc : c.snd=0) (hs : s.snd=0) (hr : r.fst=0)
    (h : p.row t c s r f (w₁*s+w₂*r)-(4*t*s*r+c*t*e)=0) :
    let x := s.fst
    let y := t.fst
    let z := r.snd
    let u := f.snd
    let b := c.fst
    0=p.O.snd+y*p.L.snd+y^2*p.D.snd+y^3*p.N.snd+b*p.Cc.snd+b*y*(-2*u-e.snd)+
      x*(p.U.snd+y*p.Xs.snd)+z*(p.V.fst+y*p.Xr.fst)+x*z*p.Z.fst+x*z*y*(-4)-
      x^2*u-x*0-3*y^2*(w₁.snd*x+w₂.fst*z) := by
  have hh := congrArg TrivSqZeroExt.snd h
  simp only [ShiftForm.row,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_zero,
    show ∀ a b : DualNumber K, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    show (2:DualNumber K).snd=0 from rfl,show (3:DualNumber K).snd=0 from rfl,
    show (2:DualNumber K).fst=(2:K) from rfl,show (3:DualNumber K).fst=(3:K) from rfl,
    show (4:DualNumber K).snd=0 from rfl,show (4:DualNumber K).fst=(4:K) from rfl,
    show ∀ a : DualNumber K, a^3=a*a*a from fun _ => by rw [pow_succ,pow_two],
    pow_two,ht,hc,hs,hr,mul_zero,zero_mul,zero_add,add_zero] at hh
  dsimp only
  linear_combination -hh


#print axioms disp_dual_third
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


theorem second_shift_third (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B)
    :
    let v := secondV q
    let Y := secondOriginalDualTarget
    let w := secondOriginalDualRow
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let L := lOf Y T
    let F := shiftForm T V W P L (Y%ₘT) 3
    let g := secondFiniteValGrade v (v A) (v B) hA
    F.good g 3 ∧ F.row w.t w.c w.s w.r (L.coeff 3-P.coeff 11)
      (W.coeff 1*w.s+W.coeff 2*w.r)-(4*w.t*w.s*w.r+w.c*w.t*P.coeff 11)=0 := by
  let v := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let P := pOf Y T
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let g := secondFiniteValGrade v (v A) (v B) hA
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hy w
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [hT.P9,hT.P11,mul_assoc]
  have hr : w.r.fst=0 := second_original_colors.2.2.2.2.2.2.2.2.2.2
  have hr' : w.r^2=0 := by
    rw [pow_two]
    apply TrivSqZeroExt.ext
    · change w.r.fst*w.r.fst=0
      rw [hr,mul_zero]
    change w.r.fst*w.r.snd+w.r.snd*w.r.fst=0
    rw [hr,zero_mul,mul_zero,zero_add]
  obtain ⟨ht,ho,hv,hp,hw,hl⟩ := second_undisplaced_grade q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  refine ⟨shift_form_good g ht hv hw hp hl ho 3 (by decide),?_⟩
  have hz : cut V (Y%ₘdFactor T W w.t w.c w.s w.r) 3=0 := by
    have h : (secRsub Y w).coeff 3=0 := congrFun secondOriginalDual_rows_zero (10:Fin 11)
    rw [secRsub,coeff_sub,coeff_C_mul,finite_low_selected_C_coeff w 3 (by decide)] at h
    exact h
  have h := shift_third_identity hy hT.cent hT.L7 hT.P10 h9 w.t w.c w.s w.r hr'
  have h10 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 10=0 :=
    second_actual_low_vanish 10 (Or.inr (Or.inl rfl))
  have h9' : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 9=0 :=
    second_actual_low_vanish 9 (Or.inl rfl)
  dsimp only at h
  rw [hz,h9',h10,mul_zero,mul_zero,sub_zero,sub_zero] at h
  exact h

#print axioms second_shift_third





end
end MultiplicationBudget.BReflection.Semilinear

