module

public import SignBudget.CornerBounds

@[expose] public section
set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Four

namespace Corner

private theorem section_cont (x : ℝ) : Continuous (F x) :=
  continuous_F.comp (continuous_const.prodMk continuous_id)

private theorem first_root :
    ∃ x r : ℝ, |x| ≤ 4 ∧ r ∈ Icc (0:ℝ) 1 ∧ F x r = 0 ∧ ∀ y, 0 ≤ F y r := by
  let K := (Icc (-4:ℝ) 4 ×ˢ Icc (0:ℝ) 1) ∩ {z : ℝ × ℝ | F z.1 z.2 = 0}
  have hc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq continuous_F continuous_const)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one (section_cont 0).continuousOn
    (show 0 ∈ Icc (F 0 1) (F 0 0) from ⟨end_neg.le,(base_pos 0).le⟩)
  have hn : K.Nonempty :=
    ⟨(0,s),⟨show (0:ℝ) ∈ Icc (-4) 4 by norm_num,hs⟩,he⟩
  obtain ⟨⟨x,r⟩,⟨⟨hx,hr⟩,hxr⟩,hmin⟩ := hc.exists_isMinOn hn
    (continuous_snd (X := ℝ) (Y := ℝ)).continuousOn
  refine ⟨x,r,abs_le.mpr hx,hr,hxr,?_⟩
  intro y
  by_contra! hy
  have hy' : |y| ≤ 4 := le_of_not_gt fun h => (out_pos h.le hr).not_ge hy.le
  obtain ⟨t,ht,he'⟩ := intermediate_value_Icc' hr.1 (section_cont y).continuousOn
    (show 0 ∈ Icc (F y r) (F y 0) from ⟨hy.le,(base_pos y).le⟩)
  have hmem : (y,t) ∈ K := ⟨⟨abs_le.mp hy',ht.1,ht.2.trans hr.2⟩,he'⟩
  have ht' : r ≤ t := hmin hmem
  have htr : t = r := le_antisymm ht.2 ht'
  exact hy.ne (htr ▸ he')

private theorem unshift {x : ℝ} (hx : |x| ≤ 4) :
    ∃ a : ℝ, a ∈ Icc 0.2350996 0.2350998 ∧ shift a = x := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  let y := center^2+x/100000000
  have hy : 0 < y := by unfold y center; linarith
  have hs := Real.sq_sqrt hy.le
  have h₁ : (0.2350996:ℝ)^2 ≤ y := by unfold y center; linarith
  have h₂ : y ≤ (0.2350998:ℝ)^2 := by unfold y center; linarith
  refine ⟨Real.sqrt y,⟨?_,?_⟩,?_⟩
  · apply (pow_le_pow_iff_left₀ (by norm_num) (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)).mp
    exact h₁.trans_eq hs.symm
  · apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by norm_num) (by decide : 2 ≠ 0)).mp
    exact hs.trans_le h₂
  · rw [shift,hs]
    unfold y
    ring

/-- Algebraic lower bound on the entire zero-intercept slice, with
a two-sided strict sign change through the selected zero. -/
theorem witness :
    ∃ a β : ℝ, a ∈ Icc 0.2350996 0.2350998 ∧
      β ∈ Icc 0.408400060469 0.408400060470 ∧
      (∀ y : ℝ, 0 ≤ -obstructionAt (C y * Z + remainder7 β 0)) ∧
      obstructionAt (C a * Z + remainder7 β 0) = 0 ∧
      (∀ᶠ t in 𝓝 β, t ≠ β → 0 < (t-β)*obstructionAt (C a * Z + remainder7 t 0)) := by
  obtain ⟨x,r,hx,hr,hF,hglobal⟩ := first_root
  obtain ⟨a,ha,hax⟩ := unshift hx
  let β := lo + r/1000000000000
  have hβ : index β = r := by unfold index β; ring
  have hβ' : β ∈ Icc 0.408400060469 0.408400060470 := by
    unfold β lo
    constructor <;> linarith [hr.1,hr.2]
  refine ⟨a,β,ha,hβ',?_,?_,?_⟩
  · intro y
    have h := F_eq y β
    rw [hβ] at h
    linarith [hglobal (shift y)]
  · have h := F_eq a β
    rw [hax,hβ,hF] at h
    linarith
  · have hc : Continuous (fun t => |index t|) := by unfold index; fun_prop
    have hr' : |r| ≤ 2 := abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have he : |index β| < 2 := by rw [hβ,abs_of_nonneg hr.1]; linarith [hr.2]
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const he] with t ht
    intro ht'
    have h := F_eq a t
    rw [hax] at h
    rcases ht'.lt_or_gt with hl|hl
    · have hs : index t < r := by rw [←hβ]; unfold index; linarith
      have hpos := decreasing hx hr' ht.le hs
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (by linarith)
    · have hs : r < index t := by rw [←hβ]; unfold index; linarith
      have hneg := decreasing hx ht.le hr' hs
      exact mul_pos (sub_pos.mpr hl) (by linarith)

end Corner

theorem corner_seven :
    ∃ a β : ℝ, a ∈ Icc 0.2350996 0.2350998 ∧ β ∈ Icc 0.408400060469 0.408400060470 ∧
      (∀ y : ℝ, 0 ≤ -obstructionAt (C y * Z + remainder7 β 0)) ∧
      obstructionAt (C a * Z + remainder7 β 0) = 0 ∧
      (∀ᶠ t in 𝓝 β, t ≠ β → 0 < (t-β)*obstructionAt (C a * Z + remainder7 t 0)) :=
  Corner.witness

end SignBudget.Four
