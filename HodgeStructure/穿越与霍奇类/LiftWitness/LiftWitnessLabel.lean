import LiftWitnessOutput
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

namespace LiftWitness

/-- The coefficient of the exterior letter x, that of a doubled letter,
and the coefficients of the mixed internal products. -/
structure Row (K : Type*) where
  head : K
  double : K
  mixed : ℕ → K

variable {K : Type*} [CommRing K]

def face (s : ℕ) (a : ℕ → K) : Row K where
  head := a 0 + (-1:K)^(s+2) * a s
  double := -a 0
  mixed i := (-1:K)^(i+2) * (a i + a (i+1))

def score (s : ℕ) (r : Row K) : K :=
  r.head + 2*r.double + ∑ i ∈ Finset.range s, r.mixed i

theorem alternating (s : ℕ) (a : ℕ → K) :
    ∑ i ∈ Finset.range s, ((-1:K)^(i+2) * (a i + a (i+1))) =
      a 0 - (-1:K)^s * a s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ,ih,pow_add,pow_succ]
    ring

theorem cancel_total (s : ℕ) (a : ℕ → K) : score s (face s a) = 0 := by
  unfold score face
  dsimp only
  rw [alternating,pow_add]
  ring

end LiftWitness
