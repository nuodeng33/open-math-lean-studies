import ThinChargeJoin

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

theorem neg_kr {X Y : Type} (a : Matrix X X ℂ) (b : Matrix Y Y ℂ) :
    (-a) ⊗ₖ b = -(a ⊗ₖ b) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [kronecker_apply, Matrix.neg_apply, neg_mul]

theorem kr_neg {X Y : Type} (a : Matrix X X ℂ) (b : Matrix Y Y ℂ) :
    a ⊗ₖ (-b) = -(a ⊗ₖ b) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [kronecker_apply, Matrix.neg_apply, mul_neg]

variable {p q : Packet}

theorem join_ss (hp : p.Good) (hq : q.Good) :
    (join p q).S * (join p q).S = 1 := by
  dsimp only [join]
  rw [← mul_kronecker_mul, hp.ss, hq.ss, one_kronecker_one]

theorem join_star (hp : p.Good) (hq : q.Good) :
    (join p q).Sᴴ = (join p q).S := by
  dsimp only [join]
  rw [conjTranspose_kronecker, hp.starS, hq.starS]

theorem join_sd (hp : p.Good) (hq : q.Good) :
    (join p q).S * (join p q).D = -((join p q).D * (join p q).S) := by
  dsimp only [join]
  simp only [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hp.sd, hq.sd, neg_kr, kr_neg, neg_add]

theorem join_sh (hp : p.Good) (hq : q.Good) :
    (join p q).S * (join p q).h = -((join p q).h * (join p q).S) := by
  dsimp only [join]
  have flip : (p.S * p.proj) * p.S = p.S * (p.S * p.proj) := by
    rw [Matrix.mul_assoc, hp.ps]
  simp only [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hp.sh, hq.sh, neg_kr, kr_neg, neg_add, flip]

theorem join_adjoint (hp : p.Good) (q : Packet) :
    (join p q).Dᴴ = p.Dᴴ ⊗ₖ (1 : Matrix q.X q.X ℂ) + p.S ⊗ₖ q.Dᴴ := by
  dsimp only [join]
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
    hp.starS, conjTranspose_one]

end ThinCharge.Packet
