import ThinChargeProjection

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

variable {X : Type} [Fintype X] [DecidableEq X]

abbrev model (D S h : Matrix X X ℂ) {r : ℕ}
    (A : Matrix X (Fin r) ℂ) (B : Matrix (Fin r) X ℂ) : Packet where
  X := X
  Y := Fin r
  D := D
  S := S
  h := h
  A := A
  B := B

theorem automatic {D S : Matrix X X ℂ} (dd : D * D = 0)
    (ss : S * S = 1) (st : Sᴴ = S) (sd : S * D = -(D * S)) :
    ∃ (r : ℕ) (A : Matrix X (Fin r) ℂ) (B : Matrix (Fin r) X ℂ) (h : Matrix X X ℂ),
      r + 2 * D.rank = Fintype.card X ∧ (model D S h A B).Good := by
  obtain ⟨h,dh,sh,dhh⟩ := normalized dd ss sd
  obtain ⟨A,B,ab⟩ := through (1 - (D*h + h*D))
  exact ⟨_, A, B, h, local_size dd dh dhh, of_split dd ss st sd sh dh ab⟩

theorem factor_capacity (p : Packet) (n : ℕ) :
    (power p n).proj.rank ≤ (Fintype.card p.Y)^n := by
  rw [← residual_size]
  exact (rank_mul_le_left (power p n).A (power p n).B).trans (rank_le_card_width _)

end ThinCharge.Packet
