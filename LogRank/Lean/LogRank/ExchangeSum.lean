module

public import LogRank.CrossNorm
public import LogRank.MatrixShrink

/-! Almost orthogonality with nonuniform charges. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

/-- Pairwise control on different sites, with a price for each site. -/
structure Separated (K : A → Matrix V V ℝ) (c : A → ℝ) : Prop where
  nn : ∀ a, 0 ≤ c a
  symm : ∀ a, (K a)ᵀ = K a
  short : ∀ a, Contractive (K a)
  cross : ∀ a b, a ≠ b → ∀ x y,
    ((K a *ᵥ x) ⬝ᵥ (K b *ᵥ y))^2 ≤ (c a)^2 * en x * ((c b)^2 * en y)

variable {K : A → Matrix V V ℝ} {c : A → ℝ}

omit [Fintype A] in
theorem Separated.bilinear (h : Separated K c) {a b : A} (hab : a ≠ b)
    (x y : V → ℝ) :
    (K a *ᵥ x) ⬝ᵥ (K b *ᵥ y) ≤ c a * Real.sqrt (en x) * (c b * Real.sqrt (en y)) := by
  have ha := h.nn a
  have hb := h.nn b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (en_nn x),Real.sq_sqrt (en_nn y)]
  exact h.cross a b hab _ _

theorem Separated.linear (h : Separated K c) (x : A → V → ℝ) :
    en (∑ a, K a *ᵥ x a) ≤
      (∑ a, en (x a)) + (∑ a, c a * Real.sqrt (en (x a)))^2 := by
  rw [en,sum_dotProduct,sq,Finset.sum_mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [dotProduct_sum]
  have h' : (∑ b, if a = b then en (x a) else 0) = en (x a) := by simp
  conv_rhs => lhs; rw [← h']
  rw [← Finset.sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    exact (h.short a _).trans (le_add_of_nonneg_right (mul_self_nonneg _))
  rw [ite_eq_right hab,zero_add]
  exact h.bilinear hab _ _

end LogRank.Exchange
