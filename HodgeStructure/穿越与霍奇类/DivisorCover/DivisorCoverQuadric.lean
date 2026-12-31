import DivisorCoverPure

namespace DivisorCover
variable {A C : Type*} [CommRing A] [CommRing C] [Algebra ℚ A] [Algebra ℚ C]

theorem centered (f : A →ₗ[ℚ] C) (l v : A) (H : C)
    (hl : f l = (9:ℚ) • H) (hv : f v = (3:ℚ) • H) :
    f (v - (1/3:ℚ) • l) = 0 := by
  rw [map_sub,map_smul,hl,hv]
  module

theorem centered_square (f : A →ₗ[ℚ] C) (l v : A) (H P : C)
    (hl : f (l^2) = (9:ℚ) • H^2) (hv : f (v*l) = (3:ℚ) • H^2)
    (hpp : f (v^2) = P) :
    f ((v - (1/3:ℚ) • l)^2) = P-H^2 := by
  have he : (v - (1/3:ℚ) • l)^2 =
      v^2 - (2/3:ℚ) • (v*l) + (1/9:ℚ) • l^2 := by
    rw [sub_sq,smul_pow, mul_assoc, mul_smul_comm,two_mul,← two_smul ℚ]
    module
  rw [he,map_add,map_sub,map_smul,map_smul,hl,hv,hpp]
  module

theorem plane_detect (H P : C) (t : C →ₗ[ℚ] ℚ)
    (h4 : t ((H^2) * H^2) = 2) (h2 : t (P * H^2) = 1) (hp : t (P * P) = 1)
    (u v : ℚ) (he : u • H^2 + v • P = 0) : u = 0 ∧ v = 0 := by
  have hx := congrArg (fun a => t (a * H^2)) he
  have hy := congrArg (fun a => t (a * P)) he
  simp only [add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul,zero_mul,map_zero,
    h4,h2,hp,mul_comm (H^2) P] at hx hy
  constructor <;> linarith

end DivisorCover
