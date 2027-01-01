import ThinChargeSign
import Mathlib.Tactic.Abel

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

variable {p q : Packet}

theorem join_split (hp : p.Good) (hq : q.Good) :
    (join p q).D * (join p q).h + (join p q).h * (join p q).D +
      (join p q).proj = 1 := by
  have a : p.D * (p.S * p.proj) = 0 := by
    rw [← hp.ps, ← Matrix.mul_assoc, hp.dp, Matrix.zero_mul]
  have b : (p.S * p.proj) * p.D = 0 := by
    rw [Matrix.mul_assoc, hp.pd, Matrix.mul_zero]
  have c : (p.S * p.proj) * p.S = p.proj := by
    rw [Matrix.mul_assoc, hp.ps, ← Matrix.mul_assoc, hp.ss, Matrix.one_mul]
  have e : p.S * (p.S * p.proj) = p.proj := by
    rw [← Matrix.mul_assoc, hp.ss, Matrix.one_mul]
  rw [join_proj]
  dsimp only [join]
  simp only [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul,
    a, b, c, e, Matrix.mul_one, Matrix.one_mul, zero_kronecker, zero_add, add_zero,
    hp.sh, neg_kr]
  let u := (1 : Matrix q.X q.X ℂ)
  calc
    _ = (p.D * p.h + p.h * p.D) ⊗ₖ u +
          p.proj ⊗ₖ (q.D * q.h + q.h * q.D + q.proj) := by
              simp only [u, add_kronecker, kronecker_add]
              abel
    _ = 1 := by rw [hq.split, ← add_kronecker, hp.split, one_kronecker_one]

theorem join_good (hp : p.Good) (hq : q.Good) : (join p q).Good :=
  ⟨join_dd hp hq, join_ss hp hq, join_star hp hq, join_sd hp hq, join_sh hp hq,
    join_pd hp hq, join_dp hp hq, join_ps hp hq, join_split hp hq⟩

end ThinCharge.Packet
