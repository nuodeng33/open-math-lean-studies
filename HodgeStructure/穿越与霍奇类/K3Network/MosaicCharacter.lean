import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Fin

namespace KSMosaic
open Finset

variable {K : Type} [Field K] [CharZero K] {r d : ℕ}

/-- An arbitrary choice of distinct d-th roots. -/
structure Roots (K : Type) [Field K] (r d : ℕ) where
  u : Fin r → K
  nz : ∀ i, u i ≠ 0
  ord : ∀ i, (u i)^d = 1
  sep : Function.Injective u

omit [CharZero K] in
theorem geometric {x : K} (h : x^d = 1) (ne : x ≠ 1) :
    ∑ k : Fin d, x^k.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => x^k)]
  have he := geom_sum_mul x d
  rw [h, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr ne)

omit [CharZero K] in
theorem characters (U : Roots K r d) (i j : Fin r) :
    (∑ k : Fin d, (U.u i)^k.val / (U.u j)^k.val) =
        if i = j then (d : K) else 0 := by
  by_cases e : i = j
  · subst j
    have zn (k : Fin d) : (U.u i)^k.val ≠ 0 := pow_ne_zero _ (U.nz i)
    simp [div_self (zn _)]
  · simp only [e, ↓reduceIte]
    have n : U.u i / U.u j ≠ 1 := fun p =>
      e (U.sep ((div_eq_one_iff_eq (U.nz j)).mp p))
    have h : (U.u i / U.u j)^d = 1 := by rw [div_pow, U.ord, U.ord, div_one]
    simpa only [div_pow] using geometric h n

end KSMosaic
