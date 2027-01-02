import RotorInverse
import RotorMirror

noncomputable section
namespace Rotor
open Matrix

variable {R I D : Type*} [Field R] [StarRing R] [LinearOrder I] [Fintype D] [DecidableEq D]

open OddRow

omit [LinearOrder I] in
theorem rephase (y z : R) (m d : ℕ)
    (hy : star y = y) (hz : star z = -((-1 : R)^m) * z) :
    star (y / ((d : R) * z)) = -(y / ((d : R) * z) * (-1:R)^m) := by
  rw [star_div₀, star_mul, star_natCast, hy, hz, neg_mul, neg_mul, mul_assoc,
    div_neg, div_mul_eq_div_div, div_eq_mul_inv y ((-1:R)^m), ← inv_pow, inv_neg, inv_one,
    mul_comm z _, mul_div_right_comm]

namespace Block
variable [Fintype I] (b : Block I D R) (a : OddRow I → I → R)

theorem antiDrive (y : OddRow I → R) (hy : ∀ s, star (y s) = y s)
    (ha : ∀ s i, i ∈ s.val → star (a s i) = -((-1 : R)^(s.val.card / 2)) * a s i)
    (i : I) : (b.drive a y i)ᴴ = -(b.drive a y i) := by
  unfold drive
  rw [conjTranspose_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : pivot s = i
  · have k : i ∈ s.val := h ▸ inside s
    have d : (s.val.erase i).card = 2 * (s.val.card / 2) := by
      rw [Finset.card_erase_of_mem k]
      have e := Nat.odd_iff.mp s.prop
      omega
    rw [ite_eq_left h, conjTranspose_smul, conjTranspose_conjTranspose,
      b.adjoint _ _ d, rephase _ _ _ _ (hy _) (ha s i k), neg_smul, mul_smul]
  · simp [h]

variable [CharZero R] [Nonempty D]

theorem recover (nz : ∀ s i, i ∈ s.val → a s i ≠ 0)
    (ha : ∀ s i, i ∈ s.val → star (a s i) = -((-1 : R)^(s.val.card / 2)) * a s i)
    (y : OddRow I → R) (hy : ∀ s, star (y s) = y s) :
    ∃ X : I → Matrix D D R, (∀ i, (X i)ᴴ = -(X i)) ∧ b.read a X = y :=
  ⟨b.drive a y, b.antiDrive a y hy ha, b.right a nz y⟩

end Block
end Rotor