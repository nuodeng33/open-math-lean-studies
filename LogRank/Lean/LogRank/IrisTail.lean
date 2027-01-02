module

public import LogRank.BrookRatesPrefix

/-! Telescoping at the critical exponent with a linear charge for the number of bands. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
open Arc Sobolev
variable {Z : Type} [Fintype Z] {d N j : ℕ} {g u : Coef Z d} {X : ℝ}

private theorem reg_eq (m : ℕ) : reg m = (((16:ℝ)^m)⁻¹)^2 := by
  rw [reg,amp,wt,← pow_mul (4:ℝ) m 2,Nat.mul_comm m 2,pow_mul (4:ℝ) 2 m,inv_pow]
  norm_num

private theorem step_pair
    (hx : ∀ m ≤ N, en (G u N m *ᵥ g) ≤ ((16:ℝ)^m * X)^2)
    (hX : 0 ≤ X) (m : ℕ) (hm : m < N) (p : Coef Z d)
    (he : p = kernel u *ᵥ Jet.one Z d) :
    |g ⬝ᵥ (G u N (m+1) *ᵥ p - G u N m *ᵥ p)| ≤ 16*X := by
  rw [← G_nested u N (Nat.le_succ m),← mulVec_mulVec,← mulVec_sub,adjoint,G_symm]
  have hg := (G_step u N m).res (Jet.one Z d)
  rw [one_en,mul_one,← he,reg_eq] at hg
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (dot_control _ _ (hx _ hm) hg).trans_eq
  rw [pow_succ' (16:ℝ) m,← mul_pow]
  field_simp

theorem pair_tail
    (hx : ∀ m ≤ N, en (G u N m *ᵥ g) ≤ ((16:ℝ)^m * X)^2)
    (hf : en g ≤ 1) (hX : 0 ≤ X) (p : Coef Z d)
    (he : p = kernel u *ᵥ Jet.one Z d) :
    |g ⬝ᵥ (p - G u N 0 *ᵥ p)| ≤ (16^N:ℝ)⁻¹ + N*(16*X) := by
  have hz : |g ⬝ᵥ (p - G u N N *ᵥ p)| ≤ (16^N:ℝ)⁻¹ := by
    have hg := (G_step u N N).res (Jet.one Z d)
    rw [one_en,mul_one,← he,reg_eq] at hg
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact (dot_control _ _ hf hg).trans_eq (one_mul _)
  rw [show p - G u N 0 *ᵥ p = (p - G u N N *ᵥ p) +
    (G u N N *ᵥ p - G u N 0 *ᵥ p) by abel,dotProduct_add]
  apply (abs_add_le _ _).trans
  refine add_le_add hz ?_
  rw [← sum_range_sub (fun m => G u N m *ᵥ p),dotProduct_sum]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m hm =>
    step_pair hx hX m (mem_range.mp hm) p he).trans_eq (by simp))

end LogRank.Iris
