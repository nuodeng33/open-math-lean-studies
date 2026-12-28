module

public import LogRank.ExchangeSum

/-! The bound on the sum of squared images costs only the sum of squared charges. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {K : A → Matrix V V ℝ} {c : A → ℝ}

theorem Separated.gram (h : Separated K c) (x : A → V → ℝ) :
    en (∑ a, K a *ᵥ x a) ≤ (1+∑ a, c a^2)*(∑ a, en (x a)) := by
  apply (h.linear x).trans
  rw [add_mul,one_mul]
  apply add_le_add le_rfl
  have hh := Angle.cs c (fun a => Real.sqrt (en (x a)))
  simp only [dotProduct,← sq,Real.sq_sqrt (en_nn _)] at hh
  exact hh

theorem Separated.stack (h : Separated K c) (x : V → ℝ) :
    (∑ a, en (K a *ᵥ x)) ≤ (1+∑ a, c a^2)*en x := by
  let y (a) := K a *ᵥ x
  let S := ∑ a, en (y a)
  have hs : S = x ⬝ᵥ ∑ a, K a *ᵥ y a := by
    rw [dotProduct_sum]
    exact sum_congr rfl fun a _ => by rw [adjoint,h.symm]; rfl
  have hh := (Angle.cs x (∑ a, K a *ᵥ y a)).trans
    (mul_le_mul_of_nonneg_left (h.gram y) (en_nn _))
  rw [← hs] at hh
  change S ≤ _
  rcases (show 0 ≤ S from sum_nonneg fun a _ => en_nn _).eq_or_lt with ht|ht
  · rw [← ht]
    exact mul_nonneg (add_nonneg zero_le_one (sum_nonneg fun _ _ => sq_nonneg _)) (en_nn _)
  apply le_of_mul_le_mul_right _ ht
  rw [← sq,mul_assoc,mul_left_comm]
  exact hh

end LogRank.Exchange
