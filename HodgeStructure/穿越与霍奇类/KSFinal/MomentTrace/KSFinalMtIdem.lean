import KSFinalMtOrder
import Mathlib.Tactic.NoncommRing

namespace KSFinal
namespace MomentTrace



variable {R S : Type*} [Ring R] [Ring S]

def defect (x : R) := x * x - x

def correct (x : R) := 3 * x ^ 2 - 2 * x ^ 3

theorem correction_defect (x : R) :
    defect (correct x) = (4 * defect x - 3) * defect x ^ 2 := by
  unfold defect correct
  noncomm_ring

theorem correction_difference (x : R) :
    correct x - x = (1 - 2 * x) * defect x := by
  unfold defect correct
  noncomm_ring

theorem correction_preserves (q : R →+* S) (x : R) (h : q (defect x) = 0) :
    q (correct x) = q x := by
  apply sub_eq_zero.mp
  rw [← map_sub, correction_difference, map_mul, h, mul_zero]

theorem correction_step (x : R) (n : ℕ) (h : defect x ^ (n + 2) = 0) :
    defect (correct x) ^ (n + 1) = 0 := by
  have hc : Commute (4 * defect x - 3) (defect x) := by
    unfold Commute SemiconjBy
    noncomm_ring
  rw [correction_defect, (hc.pow_right 2).mul_pow, ← pow_mul,
    show 2 * (n + 1) = n + 2 + n by omega, pow_add (defect x), h, zero_mul, mul_zero]

/-- Lift through a nilpotent error into a possibly noncommutative ring of
chain endomorphisms. No idempotent equivariance is assumed. -/
theorem lift_idempotent (q : R →+* S) (n : ℕ) (x : R)
    (h : q (defect x) = 0) (hn : defect x ^ (n + 1) = 0) :
    ∃ y : R, q y = q x ∧ y * y = y := by
  induction n generalizing x with
  | zero =>
    refine ⟨x, rfl, ?_⟩
    simpa [defect, sub_eq_zero] using hn
  | succ n ih =>
    have hq : q (defect (correct x)) = 0 := by
      rw [correction_defect, map_mul, map_pow, h]
      simp
    obtain ⟨y, hy, hi⟩ := ih _ hq (correction_step x n hn)
    exact ⟨y, hy.trans (correction_preserves q x h), hi⟩

end MomentTrace
end KSFinal
