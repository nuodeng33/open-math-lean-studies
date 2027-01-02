import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section
namespace NoLoss
open Polynomial

variable {R G : Type*} [CommRing R] [AddCommGroup G]

/-- No division, including on torsion coefficients. -/
theorem previous (f : R → G) (x : R) (l : ℕ)
    (dif : (fwdDiff (1 : R))^[l] f = 0)
    (zero : ∀ i : ℕ, i < l → f (x + (i : R) + 1) = 0) : f x = 0 := by
  induction l generalizing f with
  | zero => exact congrFun dif x
  | succ l ih =>
    rw [Function.iterate_succ_apply] at dif
    have one : f (x + 1) = 0 := by simpa using zero 0 (Nat.zero_lt_succ l)
    have lower := ih (fwdDiff 1 f) dif (by
      intro i hi
      simp only [fwdDiff]
      have a := zero i (Nat.lt_trans hi (Nat.lt_succ_self l))
      have b := zero (i + 1) (Nat.succ_lt_succ hi)
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at b
      rw [a,b,sub_self])
    simpa [fwdDiff, one] using lower

theorem window (f : R → G) (a l : ℕ)
    (dif : (fwdDiff (1 : R))^[l] f = 0)
    (zero : ∀ i : ℕ, i < l → f (↑a + (i : R)) = 0) : f 0 = 0 := by
  induction a with
  | zero =>
    cases l with
    | zero => exact congrFun dif 0
    | succ l => simpa using zero 0 (Nat.zero_lt_succ l)
  | succ a ih =>
    have next : ∀ i : ℕ, i < l → f (↑a + (i : R) + 1) = 0 := by
      intro i hi
      rw [add_right_comm, ← Nat.cast_succ]
      exact zero i hi
    apply ih
    intro i hi
    cases i with
    | zero => simpa using previous f a l dif next
    | succ i =>
      rw [Nat.cast_succ, ← add_assoc]
      exact next i (Nat.lt_trans (Nat.lt_succ_self i) hi)

theorem recover (p : R[X]) (h : R) (a : ℕ)
    (zero : ∀ i : ℕ, a ≤ i → p.eval (h * (i : R)) = 0) : p.eval 0 = 0 := by
  let q : R[X] := p.comp (C h * X)
  have hz : ∀ i : ℕ, i < q.natDegree + 1 → q.eval (↑a + (i : R)) = 0 := by
    intro i _
    simpa [q, eval_comp] using zero (a+i) (Nat.le_add_right a i)
  simpa [q, eval_comp] using window q.eval a _ q.fwdDiff_iter_degree_add_one_eq_zero hz

end NoLoss
