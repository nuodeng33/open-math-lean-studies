import WindowRefit

open LogRank LogRank.Jet LogRank.Square LogRank.NilTest LogRank.Compression Matrix
open scoped Classical
noncomputable section
namespace OrderWindow
namespace Refit
variable {Z X : Type} {d k n : ℕ}

variable [Fintype Z]

theorem price (h : 2*k ≤ d) {R : ℝ} (hR : 1 ≤ R) (u : Key Z d → ℝ)
    (h0 : u (empty Z d) = 0) :
    (R^(2*k+1))^2 * en (liftedFit h R u) ≤ en u := by
  rw [stretch_en, en, en, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hw : w = empty Z d
  · simp [hw,h0,stretch]
  rw [← sq,← mul_pow,stretch,← mul_assoc,← sq (u w),mul_pow]
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hn := prefix_lower h hw
  have h1 : R^(2*k+1) * (R^(raiseKey (2*k) h w).val.length)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos hr _)).mpr (pow_le_pow_right₀ hR hn)
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) h1)

theorem bounded_price (h : 2*k ≤ d) {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 < ε)
    (hs : ε ≤ 1) (hr : 1 ≤ ε^2*(R^(2*k+1))^2)
    {u : Key Z d → ℝ} (hu : en u ≤ 1) (h0 : u (empty Z d) = 0) :
    en (liftedFit h R u)^2 ≤ ε := by
  have hp := (price h hR u h0).trans hu
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hi : en (liftedFit h R u) ≤ ε^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (pow_pos hpos (2*k+1)))
    exact hp.trans (by rw [mul_comm]; exact hr)
  have hi' := hi.trans (pow_le_of_le_one hε.le hs (by decide : (2:ℕ) ≠ 0))
  exact (pow_le_of_le_one (en_nn _) (hi'.trans hs) (by decide : (2:ℕ) ≠ 0)).trans hi'

/-- Exact refit of the kind needed by CoversFits, with C=1 and an empty
    observation list, for all anchored ternary inputs satisfying its scales. -/
theorem no_tests {z : X → Z → ℝ} {x : X} (hz : ∀ i, Ternary (z i-z x))
    (h : 2*k ≤ d) {L R ε : ℝ} (hl : 1 ≤ L) (hR : 1 ≤ R)
    (hε : 0 < ε) (hs : ε ≤ 1) (hr : ((d+d : ℕ) : ℝ)+1 ≤ ε^2*(R^(2*k+1))^2)
    (p : Key Z d → ℝ) (hp : en p ≤ 1) (h0 : p (empty Z d) = 0) :
    let u := damp Z d L *ᵥ p
    ∃ g : Key Z (d+d) → ℝ,
      (∀ i, Jet.eval (R • (z i-z x)) ⬝ᵥ g = Jet.eval (z i-z x) ⬝ᵥ u) ∧ en g^2 ≤ ε := by
  intro u
  refine ⟨liftedFit h R u,fun i => exact_fit h hR u (hz i), ?_⟩
  apply bounded_price h hR hε hs ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hr)
  · exact ((damp_contractive Z d hl) p).trans hp
  · simpa only [u,damp_empty] using h0

end Refit

end OrderWindow
end
