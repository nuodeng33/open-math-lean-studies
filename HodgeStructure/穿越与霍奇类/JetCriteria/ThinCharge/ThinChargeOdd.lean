import ThinChargeFactor
import Mathlib.Tactic.NormNum

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

variable {X : Type} [Fintype X] [DecidableEq X]

theorem odd_inner {D S : Matrix X X ℂ}
    (ss : S * S = 1) (sd : S * D = -(D * S)) :
    ∃ r : Matrix X X ℂ, D * r * D = D ∧ S * r = -(r * S) := by
  obtain ⟨u,hu⟩ := inner_exists D
  have ds : D * S = -(S * D) := by rw [sd, neg_neg]
  have t : D * (S * u * S) * D = -D := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (D * S * u),
      sd, Matrix.mul_neg, ← Matrix.mul_assoc (D * S * u), ds, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.neg_mul, neg_neg, Matrix.mul_assoc S D,
      Matrix.mul_assoc S (D * u), hu, sd, Matrix.neg_mul, Matrix.mul_assoc, ss,
      Matrix.mul_one]
  refine ⟨(2 : ℂ)⁻¹ • (u - S * u * S), ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
       hu, t, sub_neg_eq_add, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, Matrix.mul_sub, Matrix.sub_mul,
       ← Matrix.mul_assoc S (S * u), ← Matrix.mul_assoc S S, ss, Matrix.one_mul,
       Matrix.mul_assoc (S * u), ss, Matrix.mul_one, neg_sub]

end ThinCharge.Packet
