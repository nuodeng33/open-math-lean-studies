import LegendreGridForm

namespace LegendreGrid

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem split_square (D Y : Matrix I I ℤ) :
    (2 : ℤ) • ((D + Y)ᵀ * (D + Y)) + (2 : ℤ) • (Yᵀ * Y) =
        Dᵀ * D + (D + Y + Y)ᵀ * (D + Y + Y) := by
  simp only [transpose_add, two_smul]
  noncomm_ring

theorem shift_cost (S : Matrix I I ℤ) (ho : Sᵀ * S = 1) :
    let Y := 1 - (S + S)
    Yᵀ * Y + ((1 + S)ᵀ * (1 + S) + (1 + S)ᵀ * (1 + S)) =
       (9 : ℤ) • (1 : Matrix I I ℤ) := by
  simp only [transpose_sub, transpose_add, transpose_one]
  calc
    _ = (3 : ℕ) • 1 + (6 : ℕ) • (Sᵀ * S) := by noncomm_ring
    _ = _ := by rw [ho]; norm_num

theorem completed {D S J : Matrix I I ℤ} {p : ℤ}
    (ho : Sᵀ * S = 1) (hd : Dᵀ * D = p • (1 : Matrix I I ℤ) + (p - 1) • J) :
    let Y := 1 - (S + S)
    (2 : ℤ) • ((D + Y)ᵀ * (D + Y)) =
      (D + Y + Y)ᵀ * (D + Y + Y) + (4 : ℤ) • ((1 + S)ᵀ * (1 + S))
        + (p - 1) • J + (p - 18) • (1 : Matrix I I ℤ) := by
  dsimp only
  have h := split_square D (1 - (S + S))
  rw [hd, two_smul, two_smul] at h
  have hx := shift_cost S ho
  dsimp only at hx
  rw [sub_smul p (18 : ℤ)]
  linear_combination (norm := abel) h - 2 • hx

end LegendreGrid
