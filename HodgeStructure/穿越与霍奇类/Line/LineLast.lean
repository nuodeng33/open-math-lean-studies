import LineDet
import Mathlib.Data.Nat.Factorial.Basic

noncomputable section
open scoped BigOperators
namespace LineCost

theorem ratio (k : ℕ) (hk : 3 ≤ k) : 5 * 5 ^ k ≤ (k + 3).factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.factorial_succ, pow_succ, ← mul_assoc]
    rw [mul_comm _ 5]
    exact Nat.mul_le_mul (show 5 ≤ k + 3 + 1 by omega) ih

theorem ratioReal (k : ℕ) (hk : 3 ≤ k) :
    (5 : ℝ) * 5 ^ k ≤ ((k + 3).factorial : ℝ) := by
  exact_mod_cast ratio k hk

theorem rowBound {d x y s : ℝ} (hs : |s| = 1) (hx : |x| ≤ d) (hy : |y| ≤ d) :
    |5 * x - s * y| ≤ 6 * d := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,hs,abs_of_pos (show (0:ℝ) < 5 by norm_num)]
  linarith

theorem signSquared {s : ℝ} (hs : |s| = 1) : s ^ 2 = 1 := by
  rw [← sq_abs,hs,one_pow]

inductive PairTerm (s : ℝ) : ℝ → ℝ → ℝ → Prop where
  | proper {d x y : ℝ} (hx : |x| ≤ d) (hy : |y| ≤ d) : PairTerm s d x y
  | first {d x y : ℝ} (t : ℝ) (ht : |t| ≤ d) (hx : 4*x = 5*t) (hy : 4*y = s*t) : PairTerm s d x y
  | second {d x y : ℝ} (t : ℝ) (ht : |t| ≤ d) (hx : 4*x = s*t) (hy : 4*y = 5*t) : PairTerm s d x y
  | add {d e x y u v : ℝ} (h : PairTerm s d x y) (g : PairTerm s e u v) :
      PairTerm s (d + e) (x + u) (y + v)

abbrev One (d s x y : ℝ) := PairTerm s d x y

theorem corrected {d s x y : ℝ} (hs : |s| = 1) (h : One d s x y) :
    |5*x - s*y| ≤ 6*d := by
  induction h with
  | proper hx hy => exact rowBound hs hx hy
  | @first d x y t ht hx hy =>
    have e : 5*x - s*y = 6*t := by
      have u : s^2 * t = t := by rw [signSquared hs,one_mul]
      nlinarith only [hx,congrArg (fun z => s*z) hy,u]
    rw [e,abs_mul,abs_of_pos (show (0:ℝ) < 6 by norm_num)]
    linarith
  | @second d x y t ht hx hy =>
    have e : 5*x - s*y = 0 := by nlinarith only [hx,congrArg (fun z => s*z) hy]
    rw [e,abs_zero]
    linarith [abs_nonneg t]
  | @add d e x y u v _ _ ih jh =>
    rw [show 5*(x+u) - s*(y+v) = (5*x-s*y) + (5*u-s*v) by ring]
    exact (abs_add_le _ _).trans (by linarith)

theorem pairDet {s : ℝ} (hs : |s| = 1) : 5*5 - s*s = 24 := by
  nlinarith [signSquared hs]

end LineCost
