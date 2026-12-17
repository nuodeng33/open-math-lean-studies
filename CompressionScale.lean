module

public import CompressionLimits

@[expose] public section

/-! The exact product fixes the scaling after the normalized no-escape
argument; all positive solutions have the same physical limit. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section

theorem compressed_full_limit {n : ℕ} (C : SeparatedOrdinary (n+1))
    (d : ℕ → Fin (n+1) → ℝ) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ' : ∀ᶠ k in atTop, 0 < δ k)
    (hd : ∀ k i, 0 < d k i)
    (hS : ∀ᶠ k in atTop, (diagonal (d k)*physicalK (compressedNodes C.x (δ k))).charpoly =
      (X-1)^(n+1)) :
    Tendsto d atTop (𝓝 (((1/(Nat.factorial (n+1) : ℝ))^(((n+1 : ℕ) : ℝ)⁻¹)) •
      (1 : Fin (n+1) → ℝ))) := by
  let u := fun k => ‖d k‖⁻¹ • d k
  let P : ℝ := 1/(Nat.factorial (n+1) : ℝ)
  have hu : Tendsto u atTop (𝓝 (1 : Fin (n+1) → ℝ)) :=
    compressed_normalized_limit C d δ hδ hδ' hd hS
  have hP := compressed_product_limit C.x C.increasing.injective d δ hδ
    (hδ'.mono (fun _ h => h.ne')) hS
  have hn (k : ℕ) : 0 < ‖d k‖ := norm_pos_iff.mpr
    (fun h => (hd k 0).ne' (congrFun h 0))
  have hd' (k : ℕ) : ‖d k‖ • u k = d k := by
    simp [u,smul_smul,mul_inv_cancel₀ (hn k).ne']
  have hU := (continuous_finsetProd Finset.univ fun i _ =>
      (continuous_apply i : Continuous (fun v : Fin (n+1) → ℝ => v i))).continuousAt.tendsto.comp hu
  have hU' : Tendsto (fun k => ∏ i, u k i) atTop (𝓝 (1 : ℝ)) := by simpa [Function.comp_def] using hU
  have he : Tendsto (fun k => (∏ i, d k i)/(∏ i, u k i)) atTop (𝓝 P) := by
    have hf : (fun k : ℕ => (∏ i, d k i)/(∏ i, u k i)) =
        (fun k : ℕ => ∏ i, d k i) / (fun k : ℕ => ∏ i, u k i) := by
      funext k
      rw [Pi.div_apply]
    rw [hf]
    simpa only [div_one,P] using hP.div hU' one_ne_zero
  have hpow : Tendsto (fun k => ‖d k‖^(n+1)) atTop (𝓝 P) := by
    refine he.congr' ?_
    filter_upwards [hU'.eventually (eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num))] with k hk
    have E : (∏ i, d k i) = ‖d k‖^(n+1) * (∏ i, u k i) := by
      conv_lhs => arg 2; ext i; rw [← hd' k]
      simp [Finset.prod_mul_distrib]
    rw [E,mul_div_cancel_right₀ _ hk]
  have hRoot := (Real.continuousAt_rpow_const P (((n+1 : ℕ) : ℝ)⁻¹)
    (Or.inr (by positivity))).tendsto.comp hpow
  have hN : Tendsto (fun k => ‖d k‖) atTop (𝓝 (P^(((n+1 : ℕ) : ℝ)⁻¹))) :=
    hRoot.congr (fun k => Real.pow_rpow_inv_natCast (norm_nonneg _) (Nat.succ_ne_zero n))
  exact (hN.smul hu).congr hd'

#print axioms IE28.compressed_full_limit

end
end IE28
