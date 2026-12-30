module

public import LogRank.RolloverCompare

/-! The exact leading coefficient, allowing any positive integral cost exponent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rollover

open Finset Real
open scoped Classical
open Filter LogRankConjecture Refine
open Refine.All
variable {X Y : Type} {a b n k p q r : ℕ} {J : ℝ} {f : X → Y → Bool}

theorem price (ha : 4 ≤ a) (hn : 40 ≤ n)
    (hj : 12000000 ≤ J) (hr : (a:ℝ)*n^2*log (base (2^96) n:ℝ) ≤ J) (b : ℕ) :
    b*(n:ℝ)*(log (base (2^96) n:ℝ)+2) ≤
      (b:ℝ)/√(2*(a:ℝ))*√(J*shape J) := by
  let x := log (base (2^96) n:ℝ)
  have hx : 64 ≤ x := by
    unfold x
    linarith only [base_log log_base (by positivity) n,log_two_gt_d9]
  have hs : 2*x+9 ≤ shape J := shape_fit hn ha hj hr
  have hp : 0 < J := by linarith only [hj]
  have hp' : 0 < shape J := by linarith only [hs,hx]
  have hh : 2*(x+2)^2 ≤ x*shape J := by
    linarith only [hx,mul_le_mul_of_nonneg_left hs (by linarith only [hx] : 0 ≤ x)]
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  rw [mul_assoc,div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),mul_pow]
  change ((n:ℝ)^2 * (x+2)^2)*(2*a) ≤ _
  change (a:ℝ)*n^2*x ≤ J at hr
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg ha'.le (sq_nonneg (n:ℝ))),
    mul_le_mul_of_nonneg_right hr hp'.le]

theorem params (ha : 4 ≤ a) (hb : 1 ≤ b) (hp : 40 ≤ p)
    (hr : power a p ≤ r) (hj : 12000000 ≤ 2+log ((r:ℝ)+1)) :
    let J := 2+log ((r:ℝ)+1)
    ∃ k s B : ℕ, p ≤ k ∧ Parameters k s B ∧ r+1 ≤ B^(a*k) ∧
      (B:ℝ)^b+1 ≤ exp ((b:ℝ)/√(2*(a:ℝ))*√(J*shape J)) := by
  intro J
  obtain ⟨n,hn,hlo,hhi⟩ := bracket ha hp hr
  have hn' := hp.trans hn
  let hs := base (2^96) (n+1)
  refine ⟨n+1,hs,hs^(n+1),by omega,
    ⟨Nat.succ_pos _,le_max_left _ _,le_max_right _ _,rfl⟩,hhi,?_⟩
  apply (log_le_iff_le_exp (by positivity)).mp
  exact (drift_limit hn' hb).trans (price ha hn' hj (lower hn' hlo) b)

end LogRank.Rollover
