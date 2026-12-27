import SecondPoleLinkShiftRange
import SecondActualShiftNormalized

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
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource


private theorem shift_sixth_scalar {F : Type} [Field F]
    (O H W V K P L r s c t g e b : DualNumber F)
    (hr : r.fst=0) (hs : s.snd=0) (hc : c.snd=0) (ht : t.snd=0) (he : e.fst=0)
    (ha : 0=O-t^2*g+c*(2*r-H)-W*s^2+2*V*s*r-s*K-r*P+t*L+r*e*b) :
    2*c.fst*r.snd-t.fst^2*g.snd=c.fst*H.snd-O.snd-t.fst*L.snd+s.fst*K.snd+
      s.fst^2*W.snd+r.snd*(P.fst-2*V.fst*s.fst) := by
  have h := congrArg TrivSqZeroExt.snd ha
  simp only [pow_two,TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_sub,TrivSqZeroExt.fst_sub,
    show ∀ u v : DualNumber F, (u*v).snd=u.fst*v.snd+u.snd*v.fst from fun _ _ => rfl,
    show ∀ u v : DualNumber F, (u*v).fst=u.fst*v.fst from fun _ _ => rfl,
    show (2:DualNumber F).fst=(2:F) from rfl,show (2:DualNumber F).snd=0 from rfl,
    hr,hs,hc,ht,he] at h
  linear_combination -h

theorem second_shift_sixth_bound (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B)
    (hs : 1<secondV q secondOriginalEvenRow.s)
    (ht : secondV q secondOriginalEvenRow.t<secondV q secondOriginalEvenRow.s)
    (hc : secondV q secondOriginalEvenRow.c<secondV q secondOriginalEvenRow.s)
    (hr : secondV q secondOriginalOddRow.r≤secondV q B) :
    secondV q (shiftb+ratio29)<secondV q B := by
  let V := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let P := pOf Y T
  let S := vOf Y T
  let W := wOf Y T
  let e := P.coeff 11
  let H := S.coeff 6*e
  let K := P.coeff 7-e*T.coeff 8
  let L := S.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*S.coeff 6-T.coeff 9*S.coeff 5)
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hy _
  have hP9 : P.coeff 9=S.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [hT.P9,hT.P11,mul_assoc]
  obtain ⟨_,_,h,_⟩ := SecondPole.three_low_slots hy hT.cent hT.L7 hT.P10 hP9 w.t w.c w.s w.r
  have h9 : (Y%ₘdFactor T W w.t w.c w.s w.r).coeff 9=0 :=
    second_actual_low_vanish 9 (Or.inl rfl)
  rw [h9,hT.L5] at h
  obtain ⟨hTg,hO,hS,hP,hW,_⟩ := second_undisplaced_grade q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  let g := secondFiniteValGrade V (V A) (V B) hA
  have hH : g.pure 1 H := g.period (by decide) (g.mul (hS 6) (hP 11))
  have hK : g.pure 3 K := by
    have hK' : g.pure 7 (e*T.coeff 8) := g.period (by decide) (g.mul (hP 11) (hTg 8))
    unfold K
    rw [sub_eq_add_neg]
    exact g.period (by decide) (g.add (hP 7) (g.neg hK'))
  have hL : g.pure 1 L := by
    have ht₀ : g.pure 6 (W.coeff 0*S.coeff 6) := g.mul (hW 0) (hS 6)
    have ht₁ : g.pure 6 (T.coeff 9*S.coeff 5) := g.period (by decide) (g.mul (hTg 9) (hS 5))
    have ht₂ : g.pure 1 (e*(T.coeff 6-W.coeff 0*S.coeff 6-T.coeff 9*S.coeff 5)) := by
      simp only [sub_eq_add_neg]
      exact g.period (by decide) (g.mul (hP 11) (g.add (g.add (hTg 6) (g.neg ht₀)) (g.neg ht₁)))
    have hv : g.pure 5 (S.coeff 5*P.coeff 8) := g.period (by decide) (g.mul (hS 5) (hP 8))
    have hw : g.pure 5 (W.coeff 2*P.coeff 7) := g.period (by decide) (g.mul (hW 2) (hP 7))
    unfold L
    refine g.add ?_ ht₂
    simp only [sub_eq_add_neg]
    exact g.period (by decide) (g.add (g.add hv (g.neg (hP 5))) (g.neg hw))
  obtain ⟨_,_,_,_,_,_,ht₀,_,hc₀,hs₀,hr₀⟩ := second_original_colors
  have hh := shift_sixth_scalar ((Y%ₘT).coeff 9) H (W.coeff 1) (S.coeff 6) K (P.coeff 8) L
    w.r w.s w.c w.t w.g e (T.coeff 9) hr₀ hs₀ hc₀ ht₀ (hP 11).1 h
  have hk : V K.snd≤V B := hK.2.trans (mul_le_of_le_one_left zero_le hA)
  have h6 : V (S.coeff 6).fst≤1 := (hS 6).2.trans hA
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have h₂ : V (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h₃ : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have hs' : V (W.coeff 1).snd<V B :=
    shift_b_weight V z.t z.c z.s u.r u.g ((Y%ₘT).coeff 9).snd L.snd K.snd (W.coeff 1).snd
      (P.coeff 8).fst (S.coeff 6).fst H.snd _ hs ht hc h₂ (zero_lt_one.trans_le hB)
      hg (hO 9).2 hL.2 hk hH.2 hr (hP 8).2 h6 hh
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
  rwa [ht₁,map_mul,h₃,one_mul] at hs'

#print axioms second_shift_sixth_bound

theorem second_shift_start (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s) :
    let V := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let Ω := max (max (V u.b) (V u.g)) 1
    let Δ := max (max (V z.a) (V z.f)) (V trueParam)
    V z.c<V z.s ∧ V u.r≤Δ*Ω ∧ V u.r<Ω ∧ V (shiftb+ratio29)<Ω := by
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
  obtain ⟨hs',ht⟩ := max_lt_iff.mp hs
  obtain ⟨O,L,E,W,hO,hL,hE,hW,h₅'⟩ := second_fifth_bound_coeff q A B
    ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
  have hc := shift_c_strict V z.t z.c z.s z.f O L E W (V A) hA' hs' ht h2 h₄ hO hL hE hW h₅'
  obtain ⟨o,l,e,ho,hl,hξ,h₄'⟩ := second_actual_fourth q A B
    ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
  have h₀ := (secondFinite_actual_high_bounds q A B hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆).1
  have he := secondFinite_actual_eta_bound q A B ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
  change V (z.x*secondFiniteActualH.snd)≤V A*V B at he
  change z.x*secondFiniteActualH.snd=3*e at hξ
  rw [hξ,map_mul,h3,one_mul] at he
  have hr := shift_r_bound V z.t z.c z.s u.r o l e secondFiniteActualH0.snd
    (V A) (V B) hs' ht hc h2 ho hl he h₀ h₄'
  have hr' := hr.trans_lt (mul_lt_of_lt_one_left hbp hA')
  have hb := second_shift_sixth_bound q A B ha0 hb0 hA'.le h₁ h₂ h₃ h₅ hd h₄ h₆
    hs' ht hc hr'.le
  change V A=_ at hA
  change V B=_ at hB
  rw [hA,hB] at hr
  rw [hB] at hr'
  change V (shiftb+ratio29)<V B at hb
  rw [hB] at hb
  exact ⟨hc,hr,hr',hb⟩

#print axioms second_shift_start

end
end MultiplicationBudget.BReflection.Semilinear



