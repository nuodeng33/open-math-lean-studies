import ThinChargeOdd

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

variable {X : Type} [Fintype X] [DecidableEq X]

theorem normalized {D S : Matrix X X ℂ} (dd : D * D = 0)
    (ss : S * S = 1) (sd : S * D = -(D * S)) :
    ∃ h : Matrix X X ℂ, D * h * D = D ∧ S * h = -(h * S) ∧ D * h * h = 0 := by
  obtain ⟨r,hr,sr⟩ := odd_inner ss sd
  let a := (1 : Matrix X X ℂ) - D * r
  have da : D * a = D := by
    dsimp only [a]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, dd, Matrix.zero_mul, sub_zero]
  have sa : S * a = a * S := by
    dsimp only [a]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      ← Matrix.mul_assoc S, sd, Matrix.neg_mul, Matrix.mul_assoc D S, sr,
      Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have ar : D * r * a = 0 := by
    dsimp only [a]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hr, sub_self]
  refine ⟨a * r, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, da, hr]
  · rw [← Matrix.mul_assoc, sa, Matrix.mul_assoc a S, sr, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc D, da, ← Matrix.mul_assoc, ar, Matrix.zero_mul]

end ThinCharge.Packet
