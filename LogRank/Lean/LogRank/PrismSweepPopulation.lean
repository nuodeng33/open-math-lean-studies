module

public import LogRank.PrismSweepJoint

/-! One application of rank regularity gives the two required strengths on exactly the same subset. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismSweep

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q r d p t : ℕ}

variable {H I J L Z Y : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {U V T : Finset Y}
    {A : Y → Matrix H I ℝ} {R : Y → Matrix H J ℝ}

theorem rescale {x c : ℝ} {v : Y → H → ℝ}
    (hx : 0 < x) (hc : 4*x ≤ c) (h : Regular c (fun i => (1/2:ℝ) • v i) U) :
    Regular x v U := by
  refine ⟨h.1,?_⟩
  intro Z _ D hD V hs hv
  have hh := h.2 D hD V hs hv
  simp only [test_mul,avg_mul] at hh
  have hp := log_nonneg (show 1 ≤ (U.card:ℝ)/V.card from
    (one_le_div (card_real hv)).mpr (Nat.cast_le.mpr (card_le_card hs)))
  have hl := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 2 * (1+log ((U.card:ℝ)/V.card))) (by positivity) hc
  have he := hh.trans (add_le_add le_rfl hl)
  rw [show 2 * (1+log ((U.card:ℝ)/V.card)) / (4*x) =
    (1/2:ℝ)^2 * (2 * (1+log ((U.card:ℝ)/V.card)) / x) by ring] at he
  linarith only [he]

theorem population (h : Room K e q r d p t) (hT : T.Nonempty)
    (hA : ∀ i, Angle.mass (A i) ≤ 1) (hR : ∀ i, Angle.mass (R i) ≤ 1)
    (har : listRank (fun i => flat (A i)) ≤ r) (hrr : listRank (fun i => flat (R i)) ≤ r) :
    ∃ U ⊆ T, log ((T.card:ℝ) / U.card) ≤ fee K d t * log (2*(r:ℝ)+1) ∧
      Regular ((t:ℝ)^(4*d+8)) (fun i => flat (A i)) U ∧
      Regular ((K:ℝ)^210000) (fun i => flat (R i)) U := by
  let v (i : Y) := flat (A i)
  let w (i : Y) := flat (R i)
  have hv (i : Y) : v i ⬝ᵥ v i ≤ 1 := (flat_mass _).trans_le (hA i)
  have hw (i : Y) : w i ⬝ᵥ w i ≤ 1 := (flat_mass _).trans_le (hR i)
  have hr := (joint_rank v w).trans (Nat.add_le_add har hrr)
  obtain ⟨U,hs,hc,hu⟩ := rank_regular h.fee_gt hT (PaneFlow.joint_short hv hw) hr
  obtain ⟨h₁,h₂⟩ := decompose hu
  have ht := h.scale.pos
  have hK := h.pos
  refine ⟨U,hs,?_,rescale (by positivity) ?_ h₁,rescale (by positivity) ?_ h₂⟩
  · simpa only [Nat.cast_add,two_mul] using hc
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)

end LogRank.PrismSweep
