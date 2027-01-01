import PcSplit

namespace PencilChain

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
variable {L : Submodule K (Module.End K H)} {f : ℕ → Module.End K H}

variable {B : H →ₗ[K] H →ₗ[K] K} {a b x y z : H}

variable {s r g u N C : Module.End K H} {d : K}

def Isometry (B : H →ₗ[K] H →ₗ[K] K) (s r : Module.End K H) :=
  ∀ v w, B (s v) w = B v (r w)

def Stable (L : Submodule K (Module.End K H)) (s r : Module.End K H) :=
  ∀ t ∈ L, s*t*r ∈ L

theorem carry (q : Isometry B s r) (v : H) :
    s * dot B v v * r = dot B (s v) (s v) := by
  ext w
  change s (dot B v v (r w)) = dot B (s v) (s v) w
  rw [dot_apply,dot_apply,map_smul,q]

theorem recover (q : Isometry B s r) (p : Stable L s r) (h : N ∈ L)
    (e : N=d • dot B x x + C) (n : d ≠ 0) (c : s*C*r=C) :
    delta B (s x) x ∈ L := by
  have b := L.sub_mem (p N h) h
  rw [e,mul_add,add_mul,c,add_sub_add_right_eq_sub,mul_smul_comm,
    smul_mul_assoc,carry q,← smul_sub] at b
  have a := L.smul_mem d⁻¹ b
  rwa [inv_smul_smul₀ n] at a

end PencilChain
