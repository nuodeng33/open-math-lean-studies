module

public import LogRank.ExchangeGram

/-! A combined bound without a factor for the number of sites. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {K : A → Matrix V V ℝ} {c : A → ℝ}

omit [Fintype A] in
theorem Separated.single (h : Separated K c) (a b : A) (x : V → ℝ) :
    (K a *ᵥ x) ⬝ᵥ (K b *ᵥ x) + (if a = b then c a^2 * en x else 0) ≤
      (if a = b then en (K a *ᵥ x) else 0) + c a * c b * en x := by
  by_cases he : a = b
  · subst b
    rw [ite_eq_left rfl,ite_eq_left rfl,sq]
    exact le_rfl
  rw [ite_eq_right he,ite_eq_right he,add_zero,zero_add]
  refine (h.bilinear he x x).trans_eq ?_
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (en_nn _)]

theorem Separated.total (h : Separated K c) (x : V → ℝ) :
    en (∑ a, K a *ᵥ x) ≤ (1+(∑ a, c a)^2)*en x := by
  have hu := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => h.single a b x
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← Finset.sum_mul,
    ← Finset.mul_sum] at hu
  rw [en,sum_dotProduct]
  simp only [dotProduct_sum]
  have hs := h.stack x
  rw [sq,add_mul,one_mul]
  rw [add_mul,one_mul] at hs
  linarith only [hu,hs]

end LogRank.Exchange
