import SecondPoleLinkShiftHeads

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


def secondShiftFormAt (i : ℕ) :=
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  shiftForm T (vOf Y T) (wOf Y T) (pOf Y T) (lOf Y T) (Y%ₘT) i

def secondShiftLeadJ :=
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  ((lOf Y T).coeff 3-(pOf Y T).coeff 11).snd

theorem second_shift_corrected :
    shiftJ=secondShiftLeadJ-3*ratio29*secondOriginalEvenRow.f-
      secondOriginalTargetLabels 30*secondOriginalOddRow.g/8 := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let T := sectionT Y w
  let j := (lOf Y T).coeff 3-(pOf Y T).coeff 11
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hy w
  have h29 : (Y.coeff 29).snd=secondOriginalTargetLabels 29 := by
    change (secondOriginalDualTarget.coeff (29:Fin 31).val).snd=_
    simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬(29:Fin 31).val=32 by decide,ite_false,zero_add]
    rfl
  have h30 : (Y.coeff 30).fst=secondOriginalTargetLabels 30 := by
    change (secondOriginalDualTarget.coeff (30:Fin 31).val).fst=_
    simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬(30:Fin 31).val=32 by decide,ite_false,zero_add]
    rfl
  have h : shiftedSlope Y w=8*j-Y.coeff 29*w.f-Y.coeff 30*w.g := by
    unfold j
    rw [hT.P11]
    rfl
  obtain ⟨_,_,_,hf,hg,_⟩ := second_original_colors
  change (shiftedSlope Y w).snd/8=j.snd-3*ratio29*z.f-secondOriginalTargetLabels 30*u.g/8
  rw [h]
  change (8*j.snd+0*j.fst-((Y.coeff 29).fst*w.f.snd+(Y.coeff 29).snd*z.f)-
    ((Y.coeff 30).fst*u.g+(Y.coeff 30).snd*w.g.fst))/8=_
  change w.f.snd=0 at hf
  change w.g.fst=0 at hg
  rw [h29,h30,hf,hg,ratio29]
  ring

theorem second_shift_J_estimate (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let H := max 1 (v z.t)
    let F := secondShiftFormAt
    let a := (F 3).U.snd/ratio29-8*(F 6).U.fst
    let b := (F 3).Xs.snd/ratio29-8*(F 6).Xs.fst
    v a≤1 ∧ v b≤1 ∧ v (z.s*(shiftJ/ratio29-5*z.f)+(-24*z.t^2)-(a+z.t*b))<H^2 := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let H := max 1 (v z.t)
  let F := secondShiftFormAt
  let U := (F 6).U.fst
  let X := (F 6).Xs.fst
  let W := (F 3).U.snd
  let Z := (F 3).Xs.snd
  have hT : 1≤H := le_max_left _ _
  have hr : v ratio29=1 := ratio29_unit q
  have hρ := (_root_.map_ne_zero v).mp (show v ratio29≠0 by rw [hr];exact one_ne_zero)
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have h30 : v (secondOriginalTargetLabels 30)≤1 := by
    rw [show v (secondOriginalTargetLabels 30)=v trueParam ^ (dst₂ (30:Fin 31)%2)
          from secondAdic_target_exact q 30,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    exact (secondAdic_trueParam_small q).le
  obtain ⟨h₁,h₂,h₃,h₄,hf',hj⟩ := second_shift_read_heads q hq ha hd hf hs
  obtain ⟨_,_,_,_,_,_,_,_,hsg,_⟩ := second_shift_scales q hq ha hd hf hs
  have aux (x y : PencilSource) (hx : v x≤1) (hy : v y≤1) : v (x/ratio29-8*y)≤1 :=
    v.map_sub_le (by rwa [map_div₀,hr,div_one]) (by rwa [map_mul,h8,one_mul])
  refine ⟨aux W U h₃ h₁,aux Z X h₄ h₂,?_⟩
  change v (z.s*z.f+3*z.t^2-(U+z.t*X))<H^2 at hf'
  change v (z.s*secondShiftLeadJ-(W+z.t*Z))<H^2 at hj
  have hA : v ((z.s*secondShiftLeadJ-(W+z.t*Z))/ratio29)<H^2 := by
    rwa [map_div₀,hr,div_one]
  have hB : v (8*(z.s*z.f+3*z.t^2-(U+z.t*X)))<H^2 := by rwa [map_mul,h8,one_mul]
  have hC : v (secondOriginalTargetLabels 30*(z.s*u.g)/8/ratio29)<H^2 := by
    rw [map_div₀,hr,div_one,map_div₀,h8,div_one,map_mul,map_mul]
    exact (mul_le_of_le_one_left zero_le h30).trans_lt
      (hsg.trans_le (by rw [pow_two];exact le_mul_of_one_le_right zero_le hT))
  have he : z.s*(shiftJ/ratio29-5*z.f)+(-24*z.t^2)-
      ((W/ratio29-8*U)+z.t*(Z/ratio29-8*X))=
      (z.s*secondShiftLeadJ-(W+z.t*Z))/ratio29-8*(z.s*z.f+3*z.t^2-(U+z.t*X))-
        secondOriginalTargetLabels 30*(z.s*u.g)/8/ratio29 := by
    rw [second_shift_corrected]
    unfold z u
    field_simp
    ring
  rw [he]
  exact v.map_sub_lt (v.map_sub_lt hA hB) hC

theorem second_shift_J_polar (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s)
    (ht : 1<secondV q secondOriginalEvenRow.t) :
    let v := secondV q
    let z := secondOriginalEvenRow
    v (shiftJ/ratio29-5*z.f)=v z.f := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let F := secondShiftFormAt
  let a := (F 3).U.snd/ratio29-8*(F 6).U.fst
  let b := (F 3).Xs.snd/ratio29-8*(F 6).Xs.fst
  obtain ⟨ha',hb',he⟩ := second_shift_J_estimate q hq ha hd hf hs
  have h := (disp_bound v z.s (shiftJ/ratio29-5*z.f) (-24*z.t^2) a z.t b
    (max 1 (v z.t)) (le_max_left _ _) (le_max_right _ _) ha' hb' he).2
    (ht.trans_le (le_max_right _ _))
  rw [max_eq_right ht.le] at h
  have hq' : v (24*z.t^2)=v z.t^2 := by
    rw [map_mul,map_pow,show v 24=1 from secondAdic_nat_unit q 24 (by decide),one_mul]
  have hh := v.map_add_eq_of_lt_left (h.trans_eq hq'.symm)
  rw [show 24*z.t^2+(z.s*(shiftJ/ratio29-5*z.f)+(-24*z.t^2))=
    z.s*(shiftJ/ratio29-5*z.f) by ring,map_mul v z.s] at hh
  obtain ⟨_,_,_,_,_,_,_,hv,_⟩ := second_shift_scales q hq ha hd hf hs
  have hp := zero_lt_one.trans ((le_max_left _ _).trans_lt hs)
  exact mul_left_cancel₀ hp.ne' (hh.trans (hq'.trans (hv ht).symm))

#print axioms secondShiftFormAt
#print axioms secondShiftLeadJ
#print axioms second_shift_corrected
#print axioms second_shift_J_estimate
#print axioms second_shift_J_polar

end
end MultiplicationBudget.BReflection.Semilinear

