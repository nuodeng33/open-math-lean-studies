import PcMixed

namespace PencilChain

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
variable {L : Submodule K (Module.End K H)} {f : ℕ → Module.End K H}

variable {B : H →ₗ[K] H →ₗ[K] K} {a b x y z : H}

def dot (B : H →ₗ[K] H →ₗ[K] K) (a b : H) : Module.End K H where
  toFun z := B b z • a
  map_add' u v := by rw [map_add,add_smul]
  map_smul' r v := by rw [map_smul,smul_eq_mul,mul_smul]; rfl

theorem dot_apply (a b z : H) : dot B a b z = B b z • a := rfl

theorem dot_mul (a b x y : H) : dot B a b * dot B x y = (B b x) • dot B a y := by
  ext z
  change dot B a b (dot B x y z) = B b x • dot B a y z
  rw [dot_apply,dot_apply,dot_apply,map_smul,smul_eq_mul,mul_comm,mul_smul]

theorem dot_kill (a b x y : H) (h : B b x = 0) : dot B a b * dot B x y = 0 := by
  rw [dot_mul,h,zero_smul]

end PencilChain
