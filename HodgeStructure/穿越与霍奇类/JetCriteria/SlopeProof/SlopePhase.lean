import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace SlopePhase
open Finset

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def factor (one t : I) (l : R) := 1 - (if t = one then l else 0)

theorem oneSlot (one : I) (l : R) (w : I → R)
    (unit : w one = 1) (balanced : ∑ t, w t = 0) :
    ∑ t, w t * factor one t l = -l := by
  simp only [factor, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib,
    sum_ite_eq', mem_univ, ↓reduceIte, unit, balanced, one_mul, zero_sub]

theorem excess (p : ℕ) (one : I) (l : R) (w : I → R)
    (unit : w one = 1) (balanced : ∑ t, w t = 0) :
    ∑ f : Fin (p+1) → I, (∏ i, w (f i)) * (1-∏ i, factor one (f i) l)
      = -((-l)^(p+1)) := by
  simp only [mul_sub, mul_one, sum_sub_distrib, ←prod_mul_distrib]
  rw [← Fintype.sum_pow w (p+1), balanced, zero_pow (Nat.succ_ne_zero p), zero_sub]
  exact congrArg Neg.neg (by
    simpa only [oneSlot one l w unit balanced] using
      (Fintype.sum_pow (fun t => w t * factor one t l) (p+1)).symm)

theorem detects {K : Type*} [CommRing K] [IsDomain K] (p : ℕ)
    (one : I) (l : K) (hl : l ≠ 0) (w : I → K)
    (unit : w one = 1) (balanced : ∑ t, w t = 0) :
    (∑ f : Fin (p+1) → I, (∏ i, w (f i)) * (1-∏ i, factor one (f i) l)) ≠ 0 := by
  rw [excess p one l w unit balanced, neg_ne_zero]
  exact pow_ne_zero _ (neg_ne_zero.mpr hl)

end SlopePhase
