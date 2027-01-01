import TiltInverseBound

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {z : ℚ} {w : ℕ} {u : ℕ → V}

theorem force (hz : Safe z) (he : Divides E C z) (hu : ∀ i, E (u i) = u (i+1))
    (ht : u (w+1) = 0) (hs : Initial E C w u) :
    ∀ i, C (u i) = predicted z w u i := by
  have h := difference (observed he hu) (reference w hz hu)
  have out : u (w+2) = 0 := by rw [← hu (w+1), ht, map_zero]
  intro i
  apply sub_eq_zero.mp
  refine unique_chain h (w:=w) ?_ ?_ ?_ ?_ i
  · rw [ht,map_zero,upper_zero,sub_zero]
  · rw [out,map_zero,upper_out z ht,sub_zero]
  · rw [predicted_zero,sub_zero]
    exact scaled_sees hs.1 hz.1
  · rw [predicted_one]
    exact scaled_sees (hs.2 _) hz.1

end TiltInverse
