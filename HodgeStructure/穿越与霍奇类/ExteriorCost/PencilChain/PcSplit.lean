import PcSaturate

namespace PencilChain

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
variable {L : Submodule K (Module.End K H)} {f : ℕ → Module.End K H}

variable {B : H →ₗ[K] H →ₗ[K] K} {a b x y z : H}

theorem dot_one (n : B a b ≠ 0) : One (dot B a a) a := by
  refine ⟨fun h => n (by rw [h,map_zero]; rfl), ?_, fun y => ⟨B a y,rfl⟩⟩
  use (B a b)⁻¹ • b
  rw [dot_apply,map_smul,smul_eq_mul,inv_mul_cancel₀ n,one_smul]

theorem jump [CharZero K] (alt : ∀ t, B t t = 0) (sw : ∀ u v, B u v = -B v u)
    (a0 : a = x + (2:K) • y) (b0 : b = x + (2:K) • z)
    (hy : B y x = 0) (hz : B z x = 0) (c : B y z ≠ 0) :
    B a x = 0 ∧ B b x = 0 ∧ B a b ≠ 0 := by
  have xy : B x z = 0 := by rw [sw,hz,neg_zero]
  have d : B a x = 0 := by rw [a0,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,alt,hy,smul_zero,add_zero]
  have e : B b x = 0 := by rw [b0,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,alt,hz,smul_zero,add_zero]
  refine ⟨d,e,?_⟩
  rw [b0,map_add,map_smul,d,zero_add,a0,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,xy,zero_add,smul_eq_mul,smul_eq_mul]
  exact mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero c)

end PencilChain
