import PcDelta

namespace PencilChain

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
variable {L : Submodule K (Module.End K H)} {f : ℕ → Module.End K H}

variable {B : H →ₗ[K] H →ₗ[K] K} {a b x y z : H}

theorem saturation [CharZero K] (cl : Closed L)
    (alt : ∀ y, B y y = 0) (sw : ∀ y z, B y z = -B z y)
    (h : B a x = 0) (k : B b x = 0) (v : B a b ≠ 0)
    (s : delta B a x ∈ L) (t : delta B b x ∈ L) :
    dot B a a ∈ L ∧ dot B x x ∈ L := by
  have xa : B x a = 0 := by rw [sw,h,neg_zero]
  have xb : B x b = 0 := by rw [sw,k,neg_zero]
  have sq := two_delta h xa (alt x)
  rw [alt,zero_smul] at sq
  have c := cl s (cl s t)
  rw [com_sq _ _ sq,three_delta h xb (alt x) k] at c
  have ab : B b a ≠ 0 := by rw [sw]; exact neg_ne_zero.mpr v
  have p := L.smul_mem (2:K)⁻¹ (L.neg_mem c)
  rw [neg_neg,inv_smul_smul₀ two_ne_zero] at p
  have q := L.smul_mem (B a b * B b a)⁻¹ p
  rw [inv_smul_smul₀ (mul_ne_zero v ab)] at q
  have r := L.sub_mem q s
  rw [delta,sub_sub_cancel] at r
  exact ⟨q,r⟩

end PencilChain
