import PcDot

namespace PencilChain

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
variable {L : Submodule K (Module.End K H)} {f : ℕ → Module.End K H}

variable {B : H →ₗ[K] H →ₗ[K] K} {a b x y z : H}

def delta (B : H →ₗ[K] H →ₗ[K] K) (a x : H) : Module.End K H :=
  dot B a a - dot B x x

theorem two_delta (h : B a x = 0) (k : B x b = 0) (l : B x x = 0) :
    delta B a x * delta B b x = B a b • dot B a b := by
  rw [delta,delta,sub_mul,mul_sub,mul_sub,dot_kill _ _ _ _ h,dot_kill _ _ _ _ k,
    dot_kill _ _ _ _ l,sub_zero,sub_zero,sub_zero,dot_mul]

theorem three_delta (h : B a x = 0) (k : B x b = 0) (l : B x x = 0)
    (t : B b x = 0) :
    delta B a x * delta B b x * delta B a x = (B a b * B b a) • dot B a a := by
  rw [two_delta h k l,delta,smul_mul_assoc,mul_sub,dot_kill _ _ _ _ t,
    sub_zero,dot_mul,mul_smul]

end PencilChain
