module

public import EulerDet

@[expose] public section

/-! Actual spectral-product equality and normalization bounds in IE28 §3. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

theorem physical_spectral_product {m : ℕ} (c d : Fin m → ℝ)
    (hc : Function.Injective c) (hn : ∀ i, c i ≠ 0)
    (h : (diagonal d*physicalK c).charpoly = (X-1)^m) :
    ∏ i, d i = (∏ i, c i)/(Nat.factorial m : ℝ) := by
  have H := congrArg (Polynomial.eval (0 : ℝ)) h
  simp only [Matrix.eval_charpoly,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_one,map_zero,zero_sub,Matrix.det_neg,Fintype.card_fin] at H
  have H' : (diagonal d*physicalK c).det = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
    simpa only [mul_one] using H
  rw [Matrix.det_mul,Matrix.det_diagonal,physicalK_det c hc hn] at H'
  have hC : ∏ i, c i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  have hM : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  field_simp [hC] at H'
  exact (eq_div_iff hM).mpr H'

theorem compressed_nodes_injective {m : ℕ} (x : Fin m → ℝ)
    (hx : Function.Injective x) {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (compressedNodes x δ) := by
  intro i j hij
  apply hx
  apply mul_left_cancel₀ hδ
  simpa only [compressedNodes,add_right_inj] using hij

theorem compressed_product_limit {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : Function.Injective x) (d : ℕ → Fin (n+1) → ℝ) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ' : ∀ᶠ k in atTop, δ k ≠ 0)
    (h : ∀ᶠ k in atTop, (diagonal (d k)*physicalK (compressedNodes x (δ k))).charpoly =
      (X-1)^(n+1)) :
    Tendsto (fun k => ∏ i, d k i) atTop (𝓝 (1/(Nat.factorial (n+1) : ℝ))) := by
  have hC : ∀ᶠ k in atTop, ∀ i, 0 < compressedNodes x (δ k) i :=
    hδ.eventually (compressedNodes_positive x)
  have hF : Continuous (fun v : ℝ => (∏ i, compressedNodes x v i)/(Nat.factorial (n+1) : ℝ)) := by
    unfold compressedNodes
    fun_prop
  have H := hF.continuousAt.tendsto.comp hδ
  have H' : Tendsto (fun k => (∏ i, compressedNodes x (δ k) i)/(Nat.factorial (n+1) : ℝ))
      atTop (𝓝 (1/(Nat.factorial (n+1) : ℝ))) := by
    simpa [compressedNodes,Function.comp_def] using H
  refine H'.congr' ?_
  filter_upwards [h,hδ',hC] with k hk hd hC
  exact (physical_spectral_product _ _ (compressed_nodes_injective x hx hd)
    (fun i => (hC i).ne') hk).symm

theorem positive_norm_bound_from_product {n : ℕ} (d : ℕ → Fin (n+1) → ℝ)
    (hD : ∀ k i, 0 ≤ d k i) {ε : ℝ} (hε : ε ≤ 1)
    (h : ∀ᶠ k in atTop, ε ≤ ∏ i, d k i) :
    ∀ᶠ k in atTop, ε ≤ ‖d k‖ := by
  filter_upwards [h] with k hk
  by_contra! hno
  have hn (i : Fin (n+1)) : d k i ≤ ‖d k‖ := by
    simpa only [Real.norm_of_nonneg (hD k i)] using norm_le_pi_norm (d k) i
  have hp : (∏ i : Fin n, d k i.succ) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => hD k i.succ) (fun i _ => (hn i.succ).trans (hno.le.trans hε))
  rw [Fin.prod_univ_succ] at hk
  exact (not_lt_of_ge (hk.trans
    ((mul_le_mul_of_nonneg_left hp (hD k 0)).trans (by simpa only [mul_one] using hn 0)))) hno

#print axioms IE28.compressed_product_limit
#print axioms IE28.positive_norm_bound_from_product

end
end IE28
