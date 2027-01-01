import TiltInverseFormula

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {z : ℚ} {w : ℕ} {u : ℕ → V}

theorem force_step (hz : Safe z) (he : Divides E C z) (hu : ∀ i, E (u i) = u (i+1))
    (ht : u (w+1) = 0) (hs : Initial E C w u) (i : ℕ) :
    C (u (i+1)) = coeff z (w+1) (i+1) • u i := by
  rw [force hz he hu ht hs,predicted,Nat.add_sub_cancel]

theorem third_lowers (he : Divides E C (-3)) (hu : ∀ i, E (u i) = u (i+1))
    (ht : u (w+1) = 0) (hs : Initial E C w u) : Falls E C (w+1) u :=
  triple_chain (fun i _ => hu i) (fun i _ => force_step q_three he hu ht hs i)

theorem safe_inv (h : Safe z) : Safe z⁻¹ := by
  refine ⟨inv_ne_zero h.1, fun i hi he => h.2 i hi ?_⟩
  rwa [inv_pow,inv_eq_one] at he

end TiltInverse
