module

public import LogRank.CalibratedTail

/-! The mean of the signed full-row deficit is zero. This controls
the excess on a set of at least half the rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {K p : ℕ} {e : ℝ}

theorem Calibrated.many [Nonempty X] [Nonempty Y] (h : Calibrated f b K p e)
    (hp : 0 < p) : ∃ A : Finset X, Fintype.card X ≤ 2*A.card ∧
      ∀ x ∈ A, -4 ≤ gap f b K e univ x := by
  have hm := h.moment (q := 1) (by decide) hp univ
  simp only [pow_one] at hm
  let g := gap f b K e univ
  let N := (Fintype.card X:ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hv x : 0 ≤ (max 0 (g x)-g x)/N :=
    div_nonneg (sub_nonneg.mpr (le_max_right _ _)) hn.le
  have he : 2*(∑ x, (max 0 (g x)-g x)/N) ≤ ((2:ℕ):ℝ)^2 := by
    rw [← sum_div,sum_sub_distrib,show (∑ x, g x) = 0 from h.zero_sum,sub_zero,
      ← mul_div_assoc,div_le_iff₀ hn]
    unfold g N
    push_cast
    linarith only [hm]
  obtain ⟨S,hs,ha⟩ := OrthogonalBound.good _ hv 2 (by decide) he
  refine ⟨S,hs,fun x hx => ?_⟩
  have hx' := ha x hx
  change N*(_/N) ≤ _ at hx'
  rw [mul_div_cancel₀ _ hn.ne'] at hx'
  push_cast at hx'
  change -4 ≤ g x
  linarith only [hx',le_max_left (0:ℝ) (g x)]

omit [Fintype X] in
theorem gap_add (T : Finset Y) (x : X) [DecidableEq Y] :
    gap f b K e T x + gap f b K e (univ \ T) x = gap f b K e univ x := by
  have hcard : (T.card:ℝ)+(↑(univ \ T).card:ℝ) = (↑(univ : Finset Y).card:ℝ) := by
    rw [add_comm]
    exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ T))
  have hsum : (∑ y ∈ T, SparsePhase.error f b x y) +
      (∑ y ∈ univ \ T, SparsePhase.error f b x y) = ∑ y, SparsePhase.error f b x y :=
    sum_add_sum_compl T (fun y => SparsePhase.error f b x y)
  unfold gap
  rw [← add_div,← mul_add,sub_add_sub_comm,hcard,← add_div,hsum]

end LogRank.Correlation
