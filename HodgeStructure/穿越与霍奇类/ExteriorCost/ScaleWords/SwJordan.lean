import SwSand

namespace ScaleWords

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {b : H →ₗ[K] V} {t : V →ₗ[K] H}
variable {a x y u v : Module.End K V}
variable {A M N : Module.End K H}
variable {L : Submodule K (Module.End K H)}

theorem turn (br : Bracket L) (s : ∀ v, b (t v) = 0)
    (p : x ∈ returns b t L) (q : y ∈ returns b t L) (m : a ∈ enters b t L) :
    x*a*y + y*a*x ∈ returns b t L := by
  obtain ⟨A,h,rfl⟩ := m
  have z := br (up b t x) p _ (br A h _ q)
  rw [expand s] at z
  exact z

theorem jordan (br : Bracket L) (s : ∀ v, b (t v) = 0)
    (n : t.comp b ∈ L) (p : x ∈ returns b t L) (m : a ∈ enters b t L) :
    x*a + a*x ∈ returns b t L := by
  have e : (1:Module.End K V) ∈ returns b t L := n
  have r := turn br s p e m
  rwa [mul_one,one_mul] at r

theorem equal_halves [CharZero K] {F : Submodule K (Module.End K V)}
    (k : x*y + y*x ∈ F) (c : x*y=y*x) : x*y ∈ F := by
  have t := F.smul_mem (2:K)⁻¹ k
  rwa [← c,← two_smul K,inv_smul_smul₀ two_ne_zero] at t

theorem seed [CharZero K] (br : Bracket L) (s : ∀ v, b (t v) = 0)
    (n : t.comp b ∈ L) (m : a ∈ enters b t L) : a ∈ returns b t L := by
  have e : (1:Module.End K V) ∈ returns b t L := n
  have z := equal_halves (jordan br s n e m) (by rw [one_mul,mul_one])
  rwa [one_mul] at z

end ScaleWords
