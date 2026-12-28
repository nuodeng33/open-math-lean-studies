module

public import LogRank.TagMin

/-! A uniform price for all strict scalar reductions passes to the full target. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Jet Matrix Compression Filter Topology

theorem fit_price_closed {X Z : Type} [Fintype Z] {d : ℕ}
    (z : X → Z → ℝ) (f : X → ℝ) (C : ℝ)
    (h : ∀ c : ℝ, 0 < c → c < 1 → ∃ v : Key Z d → ℝ,
      (∀ i, Jet.eval (z i) ⬝ᵥ v = c * f i) ∧ en v ^ 2 ≤ C) :
    ∃ v : Key Z d → ℝ, (∀ i, Jet.eval (z i) ⬝ᵥ v = f i) ∧ en v ^ 2 ≤ C := by
  obtain ⟨u, hu, _⟩ := h (1/2) (by norm_num) (by norm_num)
  let p := (2 : ℝ) • u
  have hp (i : X) : Jet.eval (z i) ⬝ᵥ p = f i := by
    rw [show p = (2 : ℝ) • u from rfl, dotProduct_smul, smul_eq_mul, hu]
    ring
  obtain ⟨v, _, _, hv, hm⟩ := minimize (degreeLE_self p) z
  refine ⟨v, fun i => (hv i).trans (hp i), ?_⟩
  have hc : Continuous (fun c : ℝ => (c^2 * en v)^2) := by fun_prop
  have ht : Tendsto (fun c : ℝ => (c^2 * en v)^2) (𝓝[<] 1) (𝓝 (en v ^ 2)) := by
    simpa only [one_pow, one_mul] using
      (hc.continuousWithinAt (x := 1) (s := Set.Iio 1)).tendsto
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with c hci
  obtain ⟨g, hg, hcost⟩ := h c hci.1 hci.2
  have heq (i : X) : Jet.eval (z i) ⬝ᵥ (c⁻¹ • g) = Jet.eval (z i) ⬝ᵥ p := by
    rw [dotProduct_smul, smul_eq_mul, hg, inv_mul_cancel_left₀ hci.1.ne', hp]
  have hmin : en v ≤ en (c⁻¹ • g) := by
    rw [← hm _ (degreeLE_self _) heq]
    exact le_add_of_nonneg_right (en_nn _)
  have hscaled := mul_le_mul_of_nonneg_left hmin (sq_nonneg c)
  rw [Square.en_factor, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hci.1.ne')] at hscaled
  exact (pow_le_pow_left₀ (mul_nonneg (sq_nonneg c) (en_nn _)) hscaled 2).trans hcost

end LogRank.NilTest
