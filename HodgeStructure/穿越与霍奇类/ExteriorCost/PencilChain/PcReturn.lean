import PcAction

namespace PencilChain

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
variable {L : Submodule K (Module.End K H)} {f : ℕ → Module.End K H}

variable {B : H →ₗ[K] H →ₗ[K] K} {a b x y z : H}

variable {s r g u N C : Module.End K H} {d : K}

theorem third [CharZero K] (cl : Closed L)
    (alt : ∀ t, B t t = 0) (sw : ∀ i j, B i j = -B j i)
    (q : Isometry B s r) (p : Stable L s r) (h : N ∈ L)
    (e : N=d • dot B x x + C) (n : d ≠ 0) (c : s*C*r=C)
    (q' : Isometry B g u) (p' : Stable L g u) (z₀ : g x = x)
    (a0 : s x = x + (2:K) • y)
    (hy : B y x = 0) (hz : B (g y) x = 0) (j : B y (g y) ≠ 0)
    (nd : ∀ v ≠ 0, ∃ w, B v w ≠ 0) (xt : x ≠ 0) :
    dot B x x ∈ L ∧ One (dot B x x) x ∧ dot B (s x) (s x) ∈ L := by
  have b0 : g (s x) = x + (2:K) • g y := by rw [a0,map_add,map_smul,z₀]
  have d₀ := recover q p h e n c
  have d₁ := p' _ d₀
  rw [delta,mul_sub,sub_mul,carry q',carry q',z₀] at d₁
  obtain ⟨aa,bb,ab⟩ := jump alt sw a0 b0 hy hz j
  obtain ⟨t,k⟩ := saturation cl alt sw aa bb ab d₀ d₁
  obtain ⟨w,nw⟩ := nd x xt
  exact ⟨k,dot_one nw,t⟩

end PencilChain
