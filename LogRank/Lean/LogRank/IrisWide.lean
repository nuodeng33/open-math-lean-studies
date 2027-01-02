module

public import LogRank.IrisReturn

/-! Any held-open primary prefix is visible even when the clocks have been normalized. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d} {g : Coef Z d}
    {α r ε : ℝ}
variable {w v : Axis Z d → ℝ}
variable {N j : ℕ} {u : Coef Z d}

private theorem primary_lower (hc : central u) (hj : j ≤ N)
    (he : ∀ i, band u N i ≤ j → 1/2 ≤ w (Sum.inl i))
    (g : Coef Z d) :
    en ((Arc.stem Z d * Arc.G u N j)ᵀ *ᵥ g) ≤
      4 * en (tensorRead (pair₁ g) (tint w (letters (Q u) V)) 1) := by
  let A := diagonal (w ∘ Sum.inl)
  have h (x : Coef Z d) :
      en ((prefixBand (band u N) j)ᵀ *ᵥ x) ≤ 4 * en (Aᵀ *ᵥ x) := by
    simp only [en_sum,prefixBand,A,diagonal_transpose,mulVec_diagonal,mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : band u N i ≤ j
    · rw [ite_eq_left hi,one_mul,mul_pow,← mul_assoc]
      apply le_mul_of_one_le_left (sq_nonneg _)
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (he i hi) 2
      simp only [Function.comp_apply]
      linarith only [hh]
    rw [ite_eq_right hi,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (first_axis g (Q u) V w) (by norm_num))
  rw [tensorRead_tint_letterWord,read_first]
  have hb := h ((letter (Q u))ᵀ *ᵥ g)
  rw [mulVec_mulVec,mulVec_mulVec,← transpose_mul,← transpose_mul,letter_prefix hc hj,
    transpose_mul,← mulVec_mulVec] at hb
  apply le_trans _ hb
  have hu := cost_one (Q_short u) ((Q u)ᵀ *ᵥ (Arc.stem Z d * Arc.G u N j)ᵀ *ᵥ g)
  rwa [mulVec_mulVec,Q_left,one_mulVec,one_mul] at hu

theorem wide_prefix (hd : 1 ≤ d) (hc : central u) (hj : j ≤ N)
    (hV : Vᵀ * V = 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hv : ∀ i, 1/2 ≤ v i ∧ v i ≤ 1)
    (hr : r^2 = d*α^2) (ha : 1 ≤ α)
    (he : ∀ i, band u N i ≤ j → 1/2 ≤ w (Sum.inl i))
    (g : Coef Z d) :
    en ((Arc.stem Z d * Arc.G u N j)ᵀ *ᵥ g) ≤
      4 * ((2:ℝ)^(12*d) * sqMean d (field g r (Q u) V w v)) := by
  apply (primary_lower hc hj he g (V := V)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (le_mul_of_one_le_left (en_nn _) (one_le_pow₀ (n := 2*1) ha)).trans
  apply unchart_read (letters_deep (Q u) V) (positive₁_pow Z d)
    (product_cost (Q_right u) hV) hw hv ha (sqMean_nn _) (pair₁ g) _ 1 le_rfl hd
  exact fun n _ hn => showAt_tensor_lower hr.ge (pair₁ g) _ n hn

end LogRank.Iris
