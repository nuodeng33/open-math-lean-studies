module
public import Ch6Upper.Plane56JointValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! The conditional transfer in Section 6.8. Only density relative to
the closed unit box is used. A geometric bound is required on the
specified interval of tolerances. -/
namespace Ch6Upper.Plane56.ThinError
open Set Filter Topology MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 23000

def controls (M γ : ℝ) : Prop :=
  ∃ D : Set Base, D ⊆ unitBox56 ∧ unitBox56 ⊆ closure D ∧
    ∀ x ∈ D, ∀ ε : ℝ, sevenError < ε → ε ≤ 1 →
      M * ε^γ < eL56 x → eH56 x ≤ M * ε^γ

theorem dense_control {M γ ε : ℝ} (h : controls M γ)
    (hl : sevenError < ε) (hr : ε ≤ 1) : jointValue ≤ M * ε^γ := by
  obtain ⟨D,_,hd,hD⟩ := h
  let L := {x : Base | min (eH56 x) (eL56 x) ≤ M * ε^γ}
  have hc : IsClosed L := isClosed_le
    (eH56_lipschitz.continuous.min eL56_lipschitz.continuous) continuous_const
  have inc : D ⊆ L := by
    intro x hx
    rcases le_or_gt (eL56 x) (M * ε^γ) with H|H
    · exact (min_le_right _ _).trans H
    · exact (min_le_left _ _).trans (hD x hx ε hl hr H)
  obtain ⟨x,hx,he⟩ := joint_max.1
  rw [←he]
  exact closure_minimal inc hc (hd hx)

theorem controls_limit {M γ : ℝ} (hg : 0 < γ) (h : controls M γ)
    (h7 : sevenError < 1) : jointValue ≤ M * sevenError^γ := by
  have ct : Continuous (fun r : ℝ => M * r^γ) :=
    continuous_const.mul (Real.continuous_rpow_const hg.le)
  have ht : Tendsto (fun r : ℝ => M * r^γ) (𝓝[>] sevenError)
      (𝓝 (M * sevenError^γ)) := (ct.tendsto _).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] sevenError, sevenError < r := self_mem_nhdsWithin
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] sevenError, r < 1 := nhdsWithin_le_nhds (gt_mem_nhds h7)
  filter_upwards [h1,h2] with r hr hu
  exact dense_control h hr hu.le

theorem transfer {M γ c : ℝ} (hm : 0 < M) (hg : 0 < γ)
    (h : controls M γ) (hc : 0 < c) (lower : c * allError^(53/2:ℝ) ≤ jointValue) :
    allError ≤ max 1 ((M/c)^(2/53:ℝ)) * sevenError^(2*γ/53) := by
  rcases seven_range.2.eq_or_lt with he|he
  · rw [he,Real.one_rpow,mul_one]
    exact eight_range.2.trans (le_max_left _ _)
  have bound : allError^(53/2:ℝ) ≤ (M/c) * sevenError^γ := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hc]
    exact lower.trans (controls_limit hg h he)
  have h0 := eight_range.1
  have h1 := seven_range.1
  have hb := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) bound (by norm_num : (0:ℝ) ≤ 2/53)
  rw [←Real.rpow_mul h0,show (53/2:ℝ) * (2/53) = 1 by norm_num,Real.rpow_one,
      Real.mul_rpow (div_pos hm hc).le (Real.rpow_nonneg h1 _),←Real.rpow_mul h1,
      show γ * (2/53) = 2*γ/53 by ring] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1 _))

theorem transfer_gap {M γ c : ℝ} (hm : 0 < M) (hg : 0 < γ) (h : controls M γ)
    (hc : 0 < c) (lower : c * allError^(53/2:ℝ) ≤ jointValue) (hp : 0 < allError) :
    0 < sevenError := by
  have ht := transfer hm hg h hc lower
  by_contra! bad
  rw [bad.antisymm seven_range.1,Real.zero_rpow (by positivity : 2*γ/53 ≠ 0),mul_zero] at ht
  exact hp.not_ge ht

#print axioms dense_control
#print axioms controls_limit
#print axioms transfer
#print axioms transfer_gap
end
end Ch6Upper.Plane56.ThinError
