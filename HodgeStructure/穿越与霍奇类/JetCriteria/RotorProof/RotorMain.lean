import RotorReal

noncomputable section
namespace Rotor
open Matrix

variable {R I D : Type*} [Field R] [StarRing R] [LinearOrder I] [Fintype D] [DecidableEq D]
 [CharZero R] [Fintype I] [Nonempty D]

namespace Block
variable (b : Block I D R)

def weights (u : R) (d : OddRow I → I → R) (s : OddRow I) (i : I) : R :=
  u^(s.val.card / 2 + 1) * d s i

theorem lift (u : R) (hu : u ≠ 0) (pu : star u = -u) (d : OddRow I → I → R)
    (hd : ∀ s i, i ∈ s.val → d s i ≠ 0) (pd : ∀ s i, i ∈ s.val → star (d s i) = d s i)
    (y : OddRow I → R) (hy : ∀ s, star (y s) = y s) :
    ∃ X : I → Matrix D D R, (∀ i, (X i)ᴴ = -(X i)) ∧ b.read (weights u d) X = y := by
  apply b.recover _ _ _ y hy
  · intro s i h
    exact mul_ne_zero (pow_ne_zero _ hu) (hd s i h)
  · intro s i h
    unfold weights
    rw [star_mul, pd s i h, star_pow, pu, neg_eq_neg_one_mul u, mul_pow,
      pow_succ (-1 : R), mul_neg_one, mul_comm (d s i), mul_assoc]

end Block
end Rotor