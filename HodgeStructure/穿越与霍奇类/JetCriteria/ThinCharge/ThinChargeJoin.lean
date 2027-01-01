import ThinChargeBase

/-! Adjoin a position on the left. The sign is needed in both d and h.
The operator h uses the residual projector before applying the right homotopy. -/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

abbrev join (p q : Packet) : Packet where
  X := p.X × q.X
  Y := p.Y × q.Y
  D := p.D ⊗ₖ (1 : Matrix q.X q.X ℂ) + p.S ⊗ₖ q.D
  S := p.S ⊗ₖ q.S
  h := p.h ⊗ₖ (1 : Matrix q.X q.X ℂ) + (p.S * p.proj) ⊗ₖ q.h
  A := p.A ⊗ₖ q.A
  B := p.B ⊗ₖ q.B

variable {p q : Packet}

theorem join_proj (p q : Packet) :
    (join p q).proj = p.proj ⊗ₖ q.proj :=
  (mul_kronecker_mul p.A p.B q.A q.B).symm

theorem join_dd (hp : p.Good) (hq : q.Good) :
    (join p q).D * (join p q).D = 0 := by
  dsimp only [join]
  simp only [ Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul,
    hp.dd, hq.dd, Matrix.one_mul, Matrix.mul_one, zero_kronecker, kronecker_zero,
    zero_add, add_zero, hp.sd]
  rw [← add_kronecker, neg_add_cancel, zero_kronecker]

theorem join_pd (hp : p.Good) (hq : q.Good) :
    (join p q).proj * (join p q).D = 0 := by
  rw [join_proj]
  dsimp only [join]
  simp only [ Matrix.mul_add, ← mul_kronecker_mul, hp.pd, hq.pd,
    zero_kronecker, kronecker_zero, add_zero]

theorem join_dp (hp : p.Good) (hq : q.Good) :
    (join p q).D * (join p q).proj = 0 := by
  rw [join_proj]
  dsimp only [join]
  simp only [ Matrix.add_mul, ← mul_kronecker_mul, hp.dp, hq.dp,
    zero_kronecker, kronecker_zero, add_zero]

theorem join_ps (hp : p.Good) (hq : q.Good) :
    (join p q).proj * (join p q).S = (join p q).S * (join p q).proj := by
  rw [join_proj]
  dsimp only [join]
  simp only [ ← mul_kronecker_mul, hp.ps, hq.ps]

end ThinCharge.Packet
