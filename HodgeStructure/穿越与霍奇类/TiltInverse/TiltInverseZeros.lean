import TiltInverseLeaf

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {z : ℚ} {w : ℕ} {u : ℕ → V}

def predicted (z : ℚ) (w : ℕ) (u : ℕ → V) (i : ℕ) :=
  coeff z (w+1) i • u (i-1)

theorem predicted_zero (z : ℚ) (w : ℕ) (u : ℕ → V) :
    predicted z w u 0 = 0 := by rw [predicted,start,zero_smul]

theorem predicted_one (z : ℚ) (w : ℕ) (u : ℕ → V) :
    predicted z w u 1 = coeff z (w+1) 1 • u 0 := by rfl

theorem upper_zero (z : ℚ) (w : ℕ) (u : ℕ → V) :
    predicted z w u (w+1) = 0 := by rw [predicted,finish,zero_smul]

theorem upper_out (z : ℚ) (hu : u (w+1) = 0) :
    predicted z w u (w+2) = 0 := by
  rw [predicted,Nat.add_sub_assoc (by decide : 1 ≤ 2)]
  change coeff z (w+1) (w+2) • u (w+1) = 0
  rw [hu,smul_zero]

theorem predicted_shift (z : ℚ) (w : ℕ) (hu : ∀ i, E (u i) = u (i+1)) (i : ℕ) :
    E (predicted z w u i) = coeff z (w+1) i • u i := by
  cases i with
  | zero => rw [predicted_zero,map_zero,start,zero_smul]
  | succ i => rw [predicted,Nat.succ_sub_one,map_smul,hu]

end TiltInverse
