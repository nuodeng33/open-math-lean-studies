import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring

namespace Ridge
open Finset Function
open scoped fwdDiff
noncomputable section

def diff (n : ℕ) (f : ℚ → ℚ) : ℚ := (Δ_[1]^[n] f) 0

def top (n : ℕ) (a : ℚ) : ℚ → ℚ := (a / n.factorial) • (fun x : ℚ => x ^ n)

def low (n : ℕ) (u : ℕ → ℚ) : ℚ → ℚ :=
  fun x => ∑ k ∈ range n, u k * x ^ k

theorem diff_add (n : ℕ) (f g : ℚ → ℚ) : diff n (f + g) = diff n f + diff n g := by
  simp [diff,fwdDiff_iter_add]

theorem diff_scale (n : ℕ) (c : ℚ) (f : ℚ → ℚ) : diff n (c • f) = c * diff n f := by
  rw [diff, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, diff]

theorem recover (n : ℕ) (a : ℚ) : diff n (top n a) = a := by
  rw [top,diff_scale,diff,fwdDiff_iter_eq_factorial,Pi.natCast_apply]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

theorem silent (n : ℕ) (u : ℕ → ℚ) : diff n (low n u) = 0 := by
  unfold low diff
  rw [ fwdDiff_iter_sum_mul_pow_eq_zero, Pi.zero_apply]

def integralOn (f : ℚ → ℚ) (n : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ n → ∃ z : ℤ, f i = z

theorem span (n : ℕ) (f : ℚ → ℚ) (h : integralOn f n) :
    ∃ z : ℤ, diff n f = z := by
  induction n generalizing f with
  | zero => simpa [diff] using h 0 (by decide)
  | succ n ih =>
    rw [diff, iterate_succ_apply]
    refine ih _ ?_
    intro i hi
    obtain ⟨a,ha⟩ := h (i+1) (Nat.succ_le_succ hi)
    obtain ⟨b,hb⟩ := h i (Nat.le.step hi)
    refine ⟨a-b, ?_⟩
    rw [fwdDiff, ←Nat.cast_succ, ha, hb, Int.cast_sub]

theorem project (n : ℕ) {u : ℕ → ℚ} {c a q : ℚ} {f g : ℚ → ℚ}
    (h : c • f = top n a + low n u + q • g) :
    c * diff n f = a + q * diff n g := by
  rw [←diff_scale,h,diff_add,diff_add,diff_scale,silent,recover,add_zero]

end
end Ridge
