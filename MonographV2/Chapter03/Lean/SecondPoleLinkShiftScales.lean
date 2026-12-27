import SecondPoleLinkShiftGrade
import SecondPoleLinkShiftSix
import SecondPoleLinkShiftOdd

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

variable {K : Type} [Field K]

theorem shift_even_read (p : ShiftForm (DualNumber K)) (t c s r f : DualNumber K)
    (hr : r.fst=0) (h : p.row t c s r f s=0) :
    let x := s.fst
    let y := t.fst
    let u := f.fst
    let b := c.fst
    0=p.O.fst+y*p.L.fst+y^2*p.D.fst+y^3*p.N.fst+b*p.Cc.fst-2*b*y*u+
      x*(p.U.fst+y*p.Xs.fst)-x^2*u-3*y^2*x := by
  have hh := congrArg TrivSqZeroExt.fst h
  simp only [ShiftForm.row,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_pow,TrivSqZeroExt.fst_zero,hr,mul_zero,zero_mul,add_zero] at hh
  exact hh.symm

theorem shift_odd_read (p : ShiftForm (DualNumber K)) (t c s r g : DualNumber K)
    (ht : t.snd=0) (hc : c.snd=0) (hs : s.snd=0) (hr : r.fst=0) (h : p.row t c s r g r=0) :
    let x := s.fst
    let y := t.fst
    let z := r.snd
    let u := g.snd
    let b := c.fst
    0=p.O.snd+y*p.L.snd+y^2*p.D.snd+y^3*p.N.snd+b*p.Cc.snd-2*b*y*u+
      x*(p.U.snd+y*p.Xs.snd)+z*(p.V.fst+y*p.Xr.fst)+x*z*p.Z.fst-x^2*u-3*y^2*z := by
  have hh := congrArg TrivSqZeroExt.snd h
  simp only [ShiftForm.row,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_zero,
    show ∀ a b : DualNumber K, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    show (2:DualNumber K).snd=0 from rfl,show (3:DualNumber K).snd=0 from rfl,
    show (2:DualNumber K).fst=(2:K) from rfl,show (3:DualNumber K).fst=(3:K) from rfl,
    show ∀ a : DualNumber K, a^3=a*a*a from fun _ => by rw [pow_succ,pow_two],
    pow_two,ht,hc,hs,hr,mul_zero,zero_mul,zero_add,add_zero] at hh
  dsimp only
  linear_combination -hh

#print axioms shift_even_read
#print axioms shift_odd_read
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


theorem second_shift_form (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B)
    (j : ℕ) (hj : j=5 ∨ j=6 ∨ j=7) :
    let v := secondV q
    let Y := secondOriginalDualTarget
    let w := secondOriginalDualRow
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let L := lOf Y T
    let F := shiftForm T V W P L (Y%ₘT) j
    let g := secondFiniteValGrade v (v A) (v B) hA
    F.good g j ∧ F.row w.t w.c w.s w.r (L.coeff j) (if j=6 then w.s else if j=5 then w.r else 0)=0 := by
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
  refine ⟨shift_form_good g ht hv hw hp hl ho j (Or.inr hj),?_⟩
  have hz : cut V (Y%ₘdFactor T W w.t w.c w.s w.r) j=0 := by
    have h : (secRsub Y w).coeff j=0 := by
      rcases hj with rfl|rfl|rfl
      · exact congrFun secondOriginalDual_rows_zero (9:Fin 11)
      · exact congrFun secondOriginalDual_rows_zero (8:Fin 11)
      exact congrFun secondOriginalDual_rows_zero (7:Fin 11)
    rw [secRsub,coeff_sub,coeff_C_mul,finite_low_selected_C_coeff w j (by omega)] at h
    exact h
  have h := shift_form_identity hy hT.cent hT.L7 hT.P10 h9 w.t w.c w.s w.r hr' j hj
  have h10 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 10=0 :=
    second_actual_low_vanish 10 (Or.inr (Or.inl rfl))
  have h9' : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 9=0 :=
    second_actual_low_vanish 9 (Or.inl rfl)
  dsimp only at h
  rw [hz,h9',h10,mul_zero,mul_zero,sub_zero,sub_zero] at h
  exact h

#print axioms second_shift_form



theorem second_shift_scales (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let V := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let T := max 1 (V z.t)
    let Δ := max (max (V z.a) (V z.f)) (V trueParam)
    V z.c<V z.s ∧ V u.r≤Δ ∧ V u.r<1 ∧ V (shiftb/ratio29+1)<1 ∧
      V u.b≤1 ∧ T^2<V z.s ∧ V z.s*V z.f≤T^2 ∧
      (1<V z.t → V z.s*V z.f=V z.t^2) ∧
      V z.s*V u.g<T ∧ V u.g<1 ∧ T*V u.g<1 := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  obtain ⟨A,hA⟩ := second_choose_high q z.a z.f trueParam
  obtain ⟨B,hB⟩ := second_choose_high q u.b u.g 1
  rw [map_one] at hB
  have h₁ : V trueParam≤V A := (le_max_right _ _).trans hA.ge
  have h₂ : 1≤V B := (le_max_right _ _).trans hB.ge
  have h₃ : V z.a≤V A := (le_max_left _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₄ : V z.f≤V A := (le_max_right _ _).trans ((le_max_left _ _).trans hA.ge)
  have h₅ : V u.b≤V B := (le_max_left _ _).trans ((le_max_left _ _).trans hB.ge)
  have h₆ : V u.g≤V B := (le_max_right _ _).trans ((le_max_left _ _).trans hB.ge)
  have hz : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hp := (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz)).trans_le h₁
  have hbp := zero_lt_one.trans_le h₂
  have ha0 := (_root_.map_ne_zero V).mp hp.ne'
  have hb0 := (_root_.map_ne_zero V).mp hbp.ne'
  obtain ⟨ha₂,hf₂⟩ := actualSecondHigh_a_f_small q hq ha hf
  have hA' : V A<1 := hA.trans_lt (max_lt (max_lt ha₂ hf₂) (secondAdic_trueParam_small q))
  have h2 : V (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h3 : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  let T := max 1 (V z.t)
  have hT : 1≤T := le_max_left _ _
  have ht : V z.t≤T := le_max_right _ _
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let P := sectionT Y w
  let L := lOf Y P
  let F := shiftForm P (vOf Y P) (wOf Y P) (pOf Y P) L (Y%ₘP)
  let g := secondFiniteValGrade V (V A) (V B) hA'.le
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hP : SectionOK Y w P := sectionT_ok hy w
  obtain ⟨_,_,_,_,_,_,hT',_,hC,hS,hR⟩ := second_original_colors
  obtain ⟨hc,hr,hr',hb⟩ := second_shift_start q hq ha hd hf hs
  change V A=_ at hA
  change V B=_ at hB
  change V u.r≤max (max (V z.a) (V z.f)) (V trueParam)*max (max (V u.b) (V u.g)) 1 at hr
  change V u.r<max (max (V u.b) (V u.g)) 1 at hr'
  change V (shiftb+ratio29)<max (max (V u.b) (V u.g)) 1 at hb
  rw [←hA,←hB] at hr
  rw [←hB] at hr' hb
  have hforms := second_shift_form q A B ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
  have h₈ : (F 6).good g 6 ∧ (F 6).row w.t w.c w.s w.r w.f w.s=0 := by
    have he : L.coeff 6=w.f := hP.L6
    rw [←he]
    exact hforms 6 (by decide)
  obtain ⟨a0,a1,a2,a3,ac,as₀,_,as₁,_,_⟩ := h₈.1
  have h6 := shift_even_read (F 6) w.t w.c w.s w.r w.f hR h₈.2
  have h := shift_even_strict V z.t z.c z.s z.f (F 6).O.fst (F 6).L.fst (F 6).D.fst
    (F 6).N.fst (F 6).Cc.fst (F 6).U.fst (F 6).Xs.fst T h2 hs hT ht hc hf₂
    ((show V (F 6).O.fst≤V A from a0.2).trans hA'.le)
    ((show V (F 6).L.fst≤V A from a1.2).trans hA'.le)
    ((show V (F 6).D.fst≤V A from a2.2).trans hA'.le)
    ((show V (F 6).N.fst≤V A from a3.2).trans hA'.le)
    ((show V (F 6).Cc.fst≤V A from ac.2).trans hA'.le) as₀.2 as₁.2 h6
  obtain ⟨hs₂,hsf,hsf'⟩ := shift_even_scale V z.t z.s z.f h3 hs hf₂ h.1 h.2
  have h₉ : (F 5).good g 5 ∧ (F 5).row w.t w.c w.s w.r w.g w.r=0 := by
    have he : L.coeff 5=w.g := hP.L5
    rw [←he]
    exact hforms 5 (by decide)
  obtain ⟨b0,b1,b2,b3,bc,bs₀,br₀,bs₁,br₁,bz⟩ := h₉.1
  have h5 := shift_odd_read (F 5) w.t w.c w.s w.r w.g hT' hC hS hR h₉.2
  have hsmall := mul_lt_of_lt_one_left hbp hA'
  obtain ⟨hsg,hg,htg⟩ := shift_odd_strict V z.t z.c z.s u.r u.g
    (F 5).O.snd (F 5).L.snd (F 5).D.snd (F 5).N.snd (F 5).Cc.snd
    (F 5).U.snd (F 5).V.fst (F 5).Xs.snd (F 5).Xr.fst (F 5).Z.fst
    (V B) T h2 h3 hbp hT ht hs₂ hc hr' h₆ b0.2 b1.2 b2.2 b3.2 bc.2
    (lt_of_le_of_lt bs₀.2 hsmall) br₀.2 (lt_of_le_of_lt bs₁.2 hsmall) br₁.2
    (le_trans bz.2 hA'.le) h5
  have hB1 : V B=1 := by
    refine (h₂.eq_or_lt.resolve_right ?_).symm
    intro h'
    have hr29 : V ratio29=1 := ratio29_unit q
    have hu : V (8*ratio29)<V B := by
      rw [map_mul,show V 8=1 from secondAdic_nat_unit q 8 (by decide),hr29,one_mul]
      exact h'
    have hb' := V.map_add_lt hb hu
    have he : shiftb+ratio29+8*ratio29=u.b := by
      rw [shiftb_physical,secondFiniteShiftedB,ratio29,
      show algebraMap ℚ PencilSource (3/8)=3/8 by norm_num]
      change u.b-3/8*secondOriginalTargetLabels 29+secondOriginalTargetLabels 29/24+
        8*(secondOriginalTargetLabels 29/24)=u.b
      ring
    rw [he] at hb'
    exact (max_lt (max_lt hb' hg) h').ne hB.symm
  rw [hB1] at hr hr' hb h₅ hsg hg htg
  rw [mul_one,hA] at hr
  rw [mul_one] at hsg
  have hratio : V (shiftb/ratio29+1)<1 := by
    have hr29 : V ratio29=1 := ratio29_unit q
    have hr0 := (_root_.map_ne_zero V).mp (show V ratio29≠0 by rw [hr29];exact one_ne_zero)
    rw [show shiftb/ratio29+1=(shiftb+ratio29)/ratio29 by rw [add_div,div_self hr0],
      map_div₀,hr29,div_one]
    exact hb
  exact ⟨hc,hr,hr',hratio,h₅,hs₂,hsf,hsf',hsg,hg,htg⟩

#print axioms second_shift_scales

end
end MultiplicationBudget.BReflection.Semilinear


