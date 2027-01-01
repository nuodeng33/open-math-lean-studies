import CaSeries

namespace CanonicalRows

variable {ι κ V W A B K : Type} [DecidableEq ι] [DecidableEq κ] [Ring A] [Ring B] [Field K]
    [Algebra K A] [Algebra K B]

theorem canonical [CharZero K] (X : Model ι V A K) (Y : Model κ W B K)
    (F : W → V) (e : K) (pos : e ≠ 0)
    (pair : ∀ w v, X.pair (F w) (F v) = e * Y.pair w v)
    (m : ℕ) (x : List V) (basis : Pairs X.pair m x) (sx : X.genusLess = m+Y.genusLess)
    (orth : ∀ v ∈ x, ∀ w, X.pair v (F w) = 0)
    (l : List (Term W K Y.genusLess))
    (self : value Y l = ((2*Y.genusLess).factorial : K) * (-1)^Y.genusLess) :
    paired X Y F e x l =
        (-1)^X.genusLess * e^Y.genusLess * ((2*Y.genusLess).factorial : K) ∧
      paired X Y F e x l ≠ 0 := by
  rw [contract X Y F e pair m x (pair_length basis) sx orth l,pf_one basis,
      self,sx,pow_add]
  have hp : ((2*Y.genusLess).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  constructor
  · ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
        (pow_ne_zero _ pos)) one_ne_zero)
        (mul_ne_zero hp (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

end CanonicalRows
