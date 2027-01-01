import TiltInverseLead

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {z : ℚ} {w : ℕ} {u : ℕ → V}

def eqMotion (E : Module.End ℚ V) (z : ℚ) (u v : ℕ → V) : Prop :=
  ∀ i, v (i+2) - (2*z) • E (v (i+1)) + z^2 • E (E (v i)) = (1-z) • u (i+1)

def Divides (E C : Module.End ℚ V) (z : ℚ) : Prop :=
  ∀ x, C (E (E x)) - (2*z) • E (C (E x)) + z^2 • E (E (C x)) = (1-z) • E x

theorem observed (h : Divides E C z) (hu : ∀ i, E (u i) = u (i+1)) :
    eqMotion E z u (fun i => C (u i)) := by
  intro i
  have e := h (u i)
  rw [hu,hu] at e
  exact e

theorem difference {t : ℕ → V} (h : eqMotion E z u v) (g : eqMotion E z u t) :
    Simple (z • E) (fun i => v i - t i) := by
  intro i
  have eq := (h i).trans (g i).symm
  unfold diff
  simp only [LinearMap.smul_apply,map_sub,map_smul]
  have e : v (i+2) = t (i+2) - (2*z) • E (t (i+1)) + z^2 • E (E (t i))
       - z^2 • E (E (v i)) + (2*z) • E (v (i+1)) := by
    rw [← eq]
    module
  rw [e]
  module

end TiltInverse
