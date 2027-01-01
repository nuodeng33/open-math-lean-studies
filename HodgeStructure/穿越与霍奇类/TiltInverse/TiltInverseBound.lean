import TiltInverseZeros

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {z : ℚ} {w : ℕ} {u : ℕ → V}

theorem reference (w : ℕ) (hz : Safe z) (hu : ∀ i, E (u i) = u (i+1)) :
    eqMotion E z u (predicted z w u) := by
  intro i
  have ht := step hz.1 (different hz) (Nat.succ_pos w) i
  rw [predicted_shift z w hu (i+1),predicted_shift z w hu i,map_smul,hu,
      predicted,Nat.add_sub_assoc (by decide : 1 ≤ 2)]
  change coeff z (w+1) (i+2) • u (i+1) -
    (2*z) • coeff z (w+1) (i+1) • u (i+1) +
    z^2 • coeff z (w+1) i • u (i+1) = (1-z) • u (i+1)
  rw [smul_smul,smul_smul,← sub_smul,← add_smul,ht]

def Initial (E C : Module.End ℚ V) (w : ℕ) (u : ℕ → V) : Prop :=
  Sees E (w+2) (C (u 0)) ∧
  ∀ a : ℚ, Sees E w (C (u 1) - a • u 0)

end TiltInverse
