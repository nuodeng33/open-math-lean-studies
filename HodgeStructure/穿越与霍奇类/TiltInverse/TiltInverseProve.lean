import TiltInverseMist

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {z : ℚ} {w : ℕ} {u : ℕ → V}

theorem swap_step (hz : Safe z) (he : Divides E ((-z) • G) z⁻¹)
    (hu : ∀ i, E (u i) = u (i+1)) (ht : u (w+1) = 0) (hs : Initial E ((-z) • G) w u)
    (i : ℕ) (hi : i+1 < w+1) :
    G (u (i+1)) = coeff z (w+1) (w+1-(i+1)) • u i := by
  have hh := force_step (safe_inv hz) he hu ht hs i
  have h' := swap_coeff (Nat.succ_pos i) (show 0 < w+1-(i+1) by omega) hz
  rw [Nat.add_sub_of_le hi.le] at h'
  rw [h',mul_smul,LinearMap.smul_apply] at hh
  exact smul_right_injective _ (neg_ne_zero.mpr hz.1) hh

theorem combined (hz : Safe z) (he : Divides E C z) (hg : Divides E ((-z) • G) z⁻¹)
    (hu : ∀ i, E (u i) = u (i+1)) (ht : u (w+1) = 0)
    (hs : Initial E C w u) (hs' : Initial E ((-z) • G) w u) :
    Falls E (adjSum E C G) (w+1) u :=
  all_chains hz (fun i _ => hu i) (fun i _ => force_step hz he hu ht hs i)
    (swap_step hz hg hu ht hs')

end TiltInverse
