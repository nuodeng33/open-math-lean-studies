import SecondPoleLinkShiftDual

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


theorem second_shift_read_heads (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let V := secondV q
    let z := secondOriginalEvenRow
    let H := max 1 (V z.t)
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let P := pOf Y T
    let L := lOf Y T
    let F := shiftForm T (vOf Y T) (wOf Y T) P L (Y%ₘT)
    let f := z.f
    let j := (L.coeff 3-P.coeff 11).snd
    V (F 6).U.fst≤1 ∧ V (F 6).Xs.fst≤1 ∧
    V (F 3).U.snd≤1 ∧ V (F 3).Xs.snd≤1 ∧
    V (z.s*f+3*z.t^2-((F 6).U.fst+z.t*(F 6).Xs.fst))<H^2 ∧
    V (z.s*j-((F 3).U.snd+z.t*(F 3).Xs.snd))<H^2 := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let P := pOf Y T
  let L := lOf Y T
  let Z := vOf Y T
  let W := wOf Y T
  let F := shiftForm T Z W P L (Y%ₘT)
  obtain ⟨hc,_,hr,hβ,hb,_,_,_,_,hg,_⟩ := second_shift_scales q hq ha hd hf hs
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  have hz : trueParam≠0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hp : V trueParam<1 := secondAdic_trueParam_small q
  have hParam : V trueParam≤V A := (le_max_right _ _).trans hA.ge
  have hA₀ := (_root_.map_ne_zero V).mp
    ((pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le hParam).ne'
  have hA₁ : V z.a≤V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have hA₂ : V z.f≤V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  obtain ⟨ha',hf'⟩ := actualSecondHigh_a_f_small q hq ha hf
  have hA' : V A<1 := hA.trans_lt (max_lt (max_lt ha' hf') hp)
  have hAB : V A*V 1<1 := by rw [map_one,mul_one];exact hA'
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  have hb₁ : V u.b≤V 1 := hb.trans (map_one V).ge
  have hg₁ : V u.g≤V 1 := hg.le.trans (map_one V).ge
  let g := secondFiniteValGrade V (V A) (V 1) hA'.le
  let H := max 1 (V z.t)
  have hT : 1≤H := le_max_left _ _
  have htt : V z.t≤H := le_max_right _ _
  have h2 : V (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h3 : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have h4 : V (4:PencilSource)=1 := secondAdic_nat_unit q 4 (by decide)
  have h0 : V 0<1 := by rw [map_zero];exact zero_lt_one
  have h6 : (F 6).good g 6 ∧ (F 6).row w.t w.c w.s w.r w.f w.s=0 := by
    have hh := second_shift_form q A 1 hA₀ one_ne_zero hA'.le hParam (map_one V).ge
      hA₁ hb₁ hd hA₂ hg₁ 6 (by decide)
    have he : L.coeff 6=w.f := ht.L6
    rw [←he]
    exact hh
  obtain ⟨a0,a1,a2,a3,ac,as₀,_,as₁,_,_⟩ := h6.1
  obtain ⟨_,_,_,_,_,_,hT',_,hC',hS,hR⟩ := second_original_colors
  have hr6 := shift_even_read (F 6) w.t w.c w.s w.r w.f hR h6.2
  have h₆ := disp_read V z.t z.c z.s 0 z.f 0 (3*z.t^2) (F 6).O.fst (F 6).L.fst
    (F 6).D.fst (F 6).N.fst (F 6).Cc.fst (-2*z.f) (F 6).U.fst 0 (F 6).Xs.fst
    0 0 0 H h3 hT htt hs hc h0 (h0.trans (hT.trans_lt hs))
    (le_trans a0.2 hA'.le) (le_trans a1.2 hA'.le) (le_trans a2.2 hA'.le)
    (le_trans a3.2 hA'.le) (le_trans ac.2 hA'.le)
    (by rw [map_mul,V.map_neg,h2,one_mul];exact hf) h0.le h0.le h0.le h0.le
    (by
      change 0=(F 6).O.fst+z.t*(F 6).L.fst+z.t^2*(F 6).D.fst+z.t^3*(F 6).N.fst+
        z.c*(F 6).Cc.fst-2*z.c*z.t*z.f+z.s*((F 6).U.fst+z.t*(F 6).Xs.fst)-
        z.s^2*z.f-3*z.t^2*z.s at hr6
      linear_combination hr6)
  let j := L.coeff 3-P.coeff 11
  let e := P.coeff 11
  let b := W.coeff 1
  let a := W.coeff 2
  have h₃ : (F 3).good g 3 ∧ (F 3).row w.t w.c w.s w.r j
      (b*w.s+a*w.r)-(4*w.t*w.s*w.r+w.c*w.t*e)=0 :=
    second_shift_third q A 1 hA₀ one_ne_zero hA'.le hParam (map_one V).ge hA₁ hb₁ hd hA₂ hg₁
  obtain ⟨b0,b1,b2,b3,bc,bs₀,br₀,bs₁,br₁,bz⟩ := h₃.1
  obtain ⟨_,_,_,hP,hW,hL⟩ := second_undisplaced_grade q A 1 hA₀ one_ne_zero hA'.le
    hParam (map_one V).ge hA₁ hb₁ hd hA₂ hg₁
  have hW1 : W.coeff 1=3*w.b-Y.coeff 29 := (actual_second_H_constant hy w).2.2.2.1
  have h29 : (Y.coeff 29).snd=secondOriginalTargetLabels 29 := by
    change (secondOriginalDualTarget.coeff (29:Fin 31).val).snd=_
    simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬(29:Fin 31).val=32 by decide,ite_false,zero_add]
    rfl
  have ht₁ : (W.coeff 1).snd=3*(shiftb+ratio29) := by
    rw [hW1,shiftb_physical,secondFiniteShiftedB,ratio29,
      show algebraMap ℚ PencilSource (3/8)=3/8 by norm_num]
    change 3*u.b+0*w.b.fst-(Y.coeff 29).snd=
      3*(u.b-3/8*secondOriginalTargetLabels 29+secondOriginalTargetLabels 29/24)
    rw [h29]
    ring
  have hb' : V b.snd<1 := by
    have hρ : V ratio29=1 := ratio29_unit q
    have hu := (_root_.map_ne_zero V).mp (show V ratio29≠0 by rw [hρ];exact one_ne_zero)
    change V (shiftb/ratio29+1)<1 at hβ
    rw [show shiftb/ratio29+1=(shiftb+ratio29)/ratio29 by rw [add_div,div_self hu],
      map_div₀,hρ,div_one] at hβ
    change V (W.coeff 1).snd<1
    rwa [ht₁,map_mul,h3,one_mul]
  have hv : V (b.snd*z.s+a.fst*u.r)<V z.s := by
    apply V.map_add_lt
    · rw [map_mul];exact mul_lt_of_lt_one_left (zero_lt_one.trans (hT.trans_lt hs)) hb'
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hr.le).trans_lt
      (le_trans (hW 2).2 hA'.le |>.trans_lt (hT.trans_lt hs))
  have he : V e.snd≤1 := le_trans (hP 11).2 hAB.le
  have hj : V j.snd≤1 := V.map_sub_le (le_trans (hL 3).2 hAB.le) he
  have hj' : V (-2*j.snd-e.snd)≤1 := V.map_sub_le (by rw [map_mul,V.map_neg,h2,one_mul];exact hj) he
  have hr3 := disp_dual_third (F 3) w.t w.c w.s w.r j e b a hT' hC' hS hR h₃.2
  have hk := disp_read V z.t z.c z.s u.r j.snd (b.snd*z.s+a.fst*u.r) 0
    (F 3).O.snd (F 3).L.snd (F 3).D.snd (F 3).N.snd (F 3).Cc.snd (-2*j.snd-e.snd)
    (F 3).U.snd (F 3).V.fst (F 3).Xs.snd (F 3).Xr.fst (F 3).Z.fst (-4)
    H h3 hT htt hs hc hr hv (le_trans b0.2 hAB.le) (le_trans b1.2 hAB.le)
    (le_trans b2.2 hAB.le) (le_trans b3.2 hAB.le) (le_trans bc.2 hAB.le) hj'
    (le_trans br₀.2 hA'.le) (le_trans br₁.2 hA'.le) bz.2 (by rw [V.map_neg,h4]) hr3
  rw [add_zero] at hk
  exact ⟨as₀.2,as₁.2,le_trans bs₀.2 (map_one V).le,le_trans bs₁.2 (map_one V).le,h₆,hk⟩

#print axioms second_shift_read_heads

end
end MultiplicationBudget.BReflection.Semilinear

