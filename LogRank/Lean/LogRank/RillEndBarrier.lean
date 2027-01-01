module

public import LogRank.RillRunReady

/-! A lower bound for a specified schedule budget, with no claim about protocol lower bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Real
variable {A W p j G : ℕ}

/-- A schedule with scale parameter `p`, exponent budget `W`, length `j`, and total gain `G`.
The charge includes the current step. No order assumption on the precisions is needed. -/
inductive Budget (p W : ℕ) : ℕ → ℕ → Prop where
  | empty : Budget p W 0 0
  | step {j G a g : ℕ} (gain : g ≤ 8*a) (charge : 64*a*p + 2*(j+1) ≤ W*p)
      (rest : Budget p W j G) : Budget p W (j+1) (G+g)

namespace Budget

theorem integrated (h : Budget p W j G) :
    8*p*G + j*(j+1) ≤ W*p*j := by
  induction h with
  | empty => simp
  | @step j G a g hg hw _ ih =>
    nlinarith only [Nat.mul_le_mul_left (8*p) hg,hw,ih]

theorem bound (h : Budget p W j G) (hi : A*p ≤ 2*G) :
    16*A*p^2 + 4*j ≤ W^2*p^2 := by
  have hs : 4*(W*p)*j ≤ (W*p)^2+(2*j)^2 := by
    nlinarith only [sq_nonneg ((W:ℤ)*p-2*j)]
  nlinarith only [h.integrated,Nat.mul_le_mul_left (4*p) hi,hs]

theorem strict (h : Budget p W j G) (hp : 0 < p) (ha : 0 < A) (hi : A*p ≤ 2*G) :
    16*A < W^2 := by
  have hj : 0 < j := by
    have hg := (Nat.mul_pos ha hp).trans_le hi
    cases h with
    | empty => omega
    | step => omega
  have hh : 16*A*p^2 < W^2*p^2 :=
    lt_of_lt_of_le (by omega : 16*A*p^2 < 16*A*p^2 + 4*j) (h.bound hi)
  exact Nat.lt_of_mul_lt_mul_right hh

/-- The square root of eight is a strict lower bound on this finite cost ratio. -/
theorem barrier (h : Budget p W j G) (hp : 0 < p) (ha : 0 < A) (hi : A*p ≤ 2*G) :
    √8 < (W:ℝ) / √(2*(A:ℝ)) := by
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
  have hh : 16*(A:ℝ) < (W:ℝ)^2 := by exact_mod_cast h.strict hp ha hi
  linarith only [hh]

end Budget

end LogRank.RillRun
