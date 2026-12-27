import SecondPoleLinkRows
import SecondPoleLinkCoordinates
import SecondActualShiftNormalized
import SecondFiniteActualMixedBounds

/-! The shifted chart with arbitrary D₄. The leading coefficient bounds are
obtained from the original high equations. The three low variables s,r,c are
not used in constructing the reciprocal grade. -/
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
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

local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

private theorem slope_snd {K : Type} [Field K] (x a b c d : DualNumber K)
    (hx : x.snd=0) :
    (a+x*b+x^2*c+x^3*d).snd=a.snd+b.snd*x.fst+c.snd*x.fst^2+d.snd*x.fst^3 := by
  rw [show x^3=x*x*x by rw [pow_succ,pow_two],pow_two]
  simp only [TrivSqZeroExt.snd_add,
    show ∀ u v : DualNumber K, (u*v).snd=u.fst*v.snd+u.snd*v.fst from fun _ _ => rfl,
    show ∀ u v : DualNumber K, (u*v).fst=u.fst*v.fst from fun _ _ => rfl,
    hx,zero_mul,mul_zero,add_zero]
  ring

private theorem slope_fst {K : Type} [Field K] (x a b c d : DualNumber K) :
    (a+x*b+x^2*c+x^3*d).fst=a.fst+b.fst*x.fst+c.fst*x.fst^2+d.fst*x.fst^3 := by
  rw [show x^3=x*x*x by rw [pow_succ,pow_two],pow_two]
  simp only [TrivSqZeroExt.fst_add,
    show ∀ u v : DualNumber K, (u*v).fst=u.fst*v.fst from fun _ _ => rfl]
  ring

theorem second_shift_without_t_bound (q : SecondActualPrime) :
    let V := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    V z.f ≤ 1 → V trueParam ≤ V z.f → V z.a ≤ V z.f →
    V z.d ≤ 1 → V u.g < 1 → V u.r ≤ 1 →
    V (shiftb/ratio29+1) < 1 → V (shiftJ/ratio29-5*z.f) = V z.f →
    V z.x ≤ 1 ∧ V z.u ≤ 1 ∧ V (z.x*z.s) ≤ V z.f := by
  dsimp only
  let V := secondV q
  let z := secondOriginalEvenRow
  let w : RowInput (DualNumber PencilSource) := {secondOriginalDualRow with t:=0}
  let Y := secondOriginalDualTarget
  let F₀ := z.f
  intro hf hParam ha hd hg hr hb' hJ
  have ht0 : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hf0 := (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ht0)).trans_le hParam
  have hb : V secondOriginalOddRow.b ≤ 1 := by
    have h := V.map_sub_eq_of_lt_right (show V (shiftb/ratio29+1) < V 1 by rw [map_one];exact hb')
    rw [add_sub_cancel_right,map_div₀,ratio29_unit,div_one,map_one,shiftb_physical] at h
    have hrat : V (algebraMap ℚ PencilSource (3/8)) ≤ 1 := by
      rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
      exact secondAdic_base_le_one q _
    have htarget : V (secondOriginalTargetLabels 29) = 1 := by
      rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]
    have hp : V (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 29) ≤ 1 := by
      rw [map_mul,htarget,mul_one]
      exact hrat
    have hl := V.map_add_le h.le hp
    unfold secondFiniteShiftedB at hl
    rwa [sub_add_cancel] at hl
  have hn : F₀ ≠ 0 := (_root_.map_ne_zero V).mp hf0.ne'
  have h1 : V 1=1 := map_one V
  have hb₁ := hb.trans h1.ge
  have hg₁ := hg.le.trans h1.ge
  let g := secondFiniteValGrade V (V F₀) (V 1) hf
  have hY : g.Good Y := secondFinite_target_grade q F₀ 1 hf hParam h1.ge
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hrat (r : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber PencilSource) r) := by
    change (0:DualNumber PencilSource).snd=0 ∧ V (algebraMap ℚ PencilSource r)≤1
    refine ⟨rfl,?_⟩
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) r]
    exact secondAdic_base_le_one q _
  have hη := secondFinite_actual_eta_bound q F₀ 1 hn one_ne_zero hf hParam h1.ge ha hb₁ hd le_rfl hg₁
  obtain ⟨hca,hcb,hcd,hcf,hcg,hcx,_,_,_,_,_⟩ := second_original_colors
  have h29 : (Y.coeff 29).fst=0 := (hY 29).1
  have h27 : (Y.coeff 27).fst=0 := (hY 27).1
  have hzero : secondFiniteActualH.fst=0 := by
    change 120*((w.a).fst)*w.b.fst-45*(w.a.fst*(Y.coeff 29).fst+w.b.fst*(Y.coeff 30).fst)+
      16*(Y.coeff 30).fst*(Y.coeff 29).fst+(Y.coeff 27).fst = 0
    rw [h29,h27,show w.b.fst=0 from hcb]
    ring
  let h := hOf Y (sectionT Y {w with x:=0})
  let e := w.x*h
  have hH : 3*h=secondFiniteActualH := actual_second_mixed_top
  have hh0 : h.fst=0 := by
    have hh : 3*h.fst=0 := (congrArg TrivSqZeroExt.fst hH).trans hzero
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have hh1 : 3*h.snd=secondFiniteActualH.snd := by
    have hh := congrArg TrivSqZeroExt.snd hH
    change 3*h.snd+0*h.fst=secondFiniteActualH.snd at hh
    simpa only [zero_mul,add_zero] using hh
  have h3 : V (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have h8 : V (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have he : g.pure 3 e := by
    change w.x.fst*h.fst=0 ∧ V e.snd ≤ V F₀*V 1
    refine ⟨by rw [hh0,mul_zero],?_⟩
    have hE : 3*e.snd=z.x*secondFiniteActualH.snd := by
      change 3*(w.x.fst*h.snd+w.x.snd*h.fst)=w.x.fst*secondFiniteActualH.snd
      rw [←hh1,hh0]
      ring
    change V (z.x*secondFiniteActualH.snd)≤V F₀*V 1 at hη
    rw [←hE,map_mul,h3,one_mul] at hη
    exact hη
  let Q := finiteHighQ Y w e
  let W := finiteHighV Y w e
  let U := finiteHighU Y w e
  let R₀ := shiftR0 Q W
  let R₁ := shiftR1 Q W U
  let R₂ := shiftR2 Q W U
  let R₃ := shiftR3 Q W U
  have hgrade : g.Good R₀ ∧ g.Good R₁ ∧ g.Good R₂ ∧ g.Good R₃ :=
    finiteHighReciprocal_good g hrat hy hY w e
      (show w.a.snd=0 ∧ V w.a.fst≤V F₀ from ⟨hca,ha⟩)
      (show w.b.fst=0 ∧ V w.b.snd≤V 1 from ⟨hcb,hb₁⟩)
      (show w.d.snd=0 ∧ V w.d.fst≤1 from ⟨hcd,hd⟩)
      (show w.f.snd=0 ∧ V w.f.fst≤V F₀ from ⟨hcf,le_rfl⟩)
      (show w.g.fst=0 ∧ V w.g.snd≤V 1 from ⟨hcg,hg₁⟩)
      he (g.zero 0)

  obtain ⟨hR₀,hR₁,hR₂,hR₃⟩ := hgrade
  have hR (j : ℕ) (hj : 4<j ∨ j=3) :
      (secS Y shiftBasePoint).coeff j = R₀.coeff j+w.x*R₁.coeff j+
        w.x^2*R₂.coeff j+w.x^3*R₃.coeff j :=
    (SecondPole.erase_t hy secondOriginalDualRow j hj).trans (finiteHighReciprocal_actual hy w j hj)
  have hA : V shiftA ≤ V F₀*(max 1 (V z.x))^3 := by
    change V ((secS Y shiftBasePoint).coeff 6).fst ≤ _
    rw [hR 6 (by decide),slope_fst]
    exact shift_cubic_bound V _ _ _ _ _ _ (hR₀ 6).2 (hR₁ 6).2 (hR₂ 6).2 (hR₃ 6).2
  have hc (P : (DualNumber PencilSource)[X]) (hp : g.Good P) :
      V (finiteMixedCoeff Y P).snd ≤ V F₀ := by
    have hh : V (finiteMixedCoeff Y P).snd ≤ V F₀*V 1 := (finiteMixedCoeff_good g hrat hY hp).2
    rwa [h1,mul_one] at hh
  have hCeq : shiftedConstraint Y shiftBasePoint =
      finiteMixedCoeff Y R₀+w.x*finiteMixedCoeff Y R₁+
      w.x^2*finiteMixedCoeff Y R₂+w.x^3*finiteMixedCoeff Y R₃ := by
    rw [shiftedConstraint,hR 3 (by decide),hR 6 (by decide),hR 5 (by decide)]
    unfold finiteMixedCoeff
    ring
  have h29u : V ratio29=1 := ratio29_unit q
  have hC : V (shiftC/ratio29) ≤ V F₀*(max 1 (V z.x))^3 := by
    change V ((shiftedConstraint Y shiftBasePoint).snd/8/ratio29) ≤ _
    rw [map_div₀,h29u,div_one,map_div₀,h8,div_one,hCeq,slope_snd (hx:=hcx)]
    exact shift_cubic_bound V _ _ _ _ _ _ (hc R₀ hR₀) (hc R₁ hR₁) (hc R₂ hR₂) (hc R₃ hR₃)
  have hshift : V shifta ≤ V F₀ := by
    have h30 : V (Y.coeff 30).fst ≤ V F₀ := (hY 30).2
    change V ((8*w.a.fst-3*(Y.coeff 30).fst)/8) ≤ _
    rw [map_div₀,h8,div_one]
    apply V.map_sub_le
    · rw [map_mul,h8,one_mul];exact ha
    rw [map_mul,h3,one_mul];exact h30
  have hgr : V (secondOriginalOddRow.g/ratio29)<1 := by rw [map_div₀,h29u,div_one];exact hg
  have hrr : V (secondOriginalOddRow.r/ratio29)≤1 := by rw [map_div₀,h29u,div_one];exact hr
  have har : V (shifta*(secondOriginalOddRow.r/ratio29)) ≤ V F₀ := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hrr).trans hshift
  have hB (P : (DualNumber PencilSource)[X]) (hP : g.Good P) :
      V ((P.coeff 5).snd/ratio29)≤1 := by
    rw [map_div₀,h29u,div_one]
    exact le_trans (show V (P.coeff 5).snd≤V 1 from (hP 5).2) h1.le
  have hl : (R₃.coeff 5).snd = -8*shiftb := by
    have h := congrArg TrivSqZeroExt.snd (finiteHighReciprocal_leading hy w).2.1
    change (R₃.coeff 5).snd = -(8*w.b-3*Y.coeff 29).snd at h
    change (R₃.coeff 5).snd = -8*((8*w.b-3*Y.coeff 29).snd/8)
    rw [h]
    ring
  have h5 : V (5:PencilSource)=1 := secondAdic_nat_unit q 5 (by decide)
  have hlead : 1<V z.x → V (shiftB/ratio29)=(V z.x)^3 := by
    intro hxp
    have h : shiftB/ratio29 = (R₀.coeff 5).snd/ratio29+
        (R₁.coeff 5).snd/ratio29*z.x+(R₂.coeff 5).snd/ratio29*z.x^2+
        (-8*(shiftb/ratio29))*z.x^3 := by
      change ((secS Y shiftBasePoint).coeff 5).snd/ratio29=_
      rw [hR 5 (by decide),slope_snd (hx:=hcx),hl]
      change ((R₀.coeff 5).snd+(R₁.coeff 5).snd*z.x+(R₂.coeff 5).snd*z.x^2+
        -8*shiftb*z.x^3)/ratio29=_
      ring
    rw [h]
    exact shift_leading_cubic V _ _ _ _ _ (hB R₀ hR₀) (hB R₁ hR₁) (hB R₂ hR₂) hb' h8 hxp
  refine shift_pole_or_finite V shiftA (shiftB/ratio29) (shiftC/ratio29) z.f
    (secondOriginalOddRow.g/ratio29) z.x z.s (shiftJ/ratio29) shifta (shiftb/ratio29)
    (secondOriginalOddRow.r/ratio29) z.u hf0 hb' hJ h5.le hgr hrr hA hC har hlead
    actual_shift_rows.1 ?_ ?_
  · linear_combination actual_shift_second_row / ratio29
  linear_combination actual_shift_rows.2 / ratio29

/-- On the overlarge s branch, the original shifted row
forces the first quotient x/f to have zero residue. -/
def secondShiftControl (q : SecondActualPrime) : Prop :=
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  V trueParam ≤ V z.f → V z.a ≤ V z.f →
  V u.g < 1 → V u.r ≤ 1 →
  V (shiftb/ratio29+1) < 1 → V (shiftJ/ratio29-5*z.f)=V z.f →
  V (z.x/z.f)<1 ∧ V z.u≤1

theorem second_escape_control (q : SecondActualPrime)
    (hd : secondV q secondOriginalEvenRow.d ≤ 1)
    (hf : secondV q secondOriginalEvenRow.f ≤ 1)
    (hs : 1 < secondV q secondOriginalEvenRow.s) : secondShiftControl q := by
  let V := secondV q
  let z := secondOriginalEvenRow
  unfold secondShiftControl
  dsimp only
  intro hParam ha hg hr hb hJ
  obtain ⟨_,hu,hxs⟩ := second_shift_without_t_bound q hf hParam ha hd hg hr hb hJ
  have ht0 : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hp : 0<V z.f := (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ht0)).trans_le hParam
  rw [map_mul] at hxs
  refine ⟨?_,hu⟩
  rw [map_div₀,div_lt_one₀ hp]
  exact (mul_lt_mul_iff_left₀ (zero_lt_one.trans hs)).mp
    (hxs.trans_lt (lt_mul_of_one_lt_right hp hs))

#print axioms secondShiftControl
#print axioms second_escape_control
#print axioms second_shift_without_t_bound

end
end MultiplicationBudget.BReflection.Semilinear

