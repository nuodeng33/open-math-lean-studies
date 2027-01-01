import ThinChargePower

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

theorem rank_sum_bound {I J : Type} [Fintype I] [Fintype J] (a b : Matrix I J ℂ) :
    (a+b).rank ≤ a.rank + b.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
      mulVecLin_add]
  have hz := Submodule.finrank_sup_add_finrank_inf_eq a.mulVecLin.range b.mulVecLin.range
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    ((Nat.le_add_right _ _).trans_eq hz)

variable {p : Packet}
variable {I J : Type}

theorem columns (hp : p.Good) (F : Matrix p.X I ℂ) (hF : p.D * F = 0) :
    F = p.proj * F + p.D * (p.h * F) := by
  have eq := congrArg (fun x : Matrix p.X p.X ℂ => x * F) hp.split
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc p.h, hF, Matrix.mul_zero,
      add_zero, Matrix.one_mul, Matrix.mul_assoc] at eq
  exact eq.symm.trans (add_comm _ _)

theorem pairing (hp : p.Good) (F : Matrix p.X I ℂ) (G : Matrix J p.X ℂ)
    (hF : p.D * F = 0) (hG : G * p.D = 0) :
    G * F = G * (p.proj * F) := by
  calc
    G * F = G * (p.proj * F + p.D * (p.h * F)) := by rw [← columns hp F hF]
    _ = _ := by rw [Matrix.mul_add, ← Matrix.mul_assoc G p.D, hG, Matrix.zero_mul, add_zero]

variable [Fintype I]

theorem ghost_rank (hp : p.Good) (F : Matrix p.X I ℂ) (G : Matrix J p.X ℂ)
    (hF : p.D * F = 0) (hG : G * p.D = 0) :
    (G * F).rank ≤ (p.proj * F).rank := by
  rw [pairing hp F G hF hG]
  exact rank_mul_le_right _ _

omit [Fintype I] in
theorem gram_split (hp : p.Good) (F : Matrix p.X I ℂ) (hF : p.D * F = 0) :
    Fᴴ * F = Fᴴ * (p.proj * F) + (p.Dᴴ * F)ᴴ * (p.h * F) := by
  calc
    Fᴴ * F = Fᴴ * (p.proj * F + p.D * (p.h * F)) := by rw [← columns hp F hF]
    _ = _ := by rw [Matrix.mul_add, conjTranspose_mul, conjTranspose_conjTranspose,
       Matrix.mul_assoc]

theorem closed_rank (hp : p.Good) (F : Matrix p.X I ℂ) (hF : p.D * F = 0) :
    F.rank ≤ (p.proj * F).rank + (p.Dᴴ * F).rank := by
  calc
    F.rank = (Fᴴ * F).rank := (rank_conjTranspose_mul_self F).symm
    _ ≤ _ := by
      rw [gram_split hp F hF]
      exact (rank_sum_bound _ _).trans (Nat.add_le_add
        (rank_mul_le_right _ _) ((rank_mul_le_left _ _).trans_eq (rank_conjTranspose _)))

end ThinCharge.Packet
