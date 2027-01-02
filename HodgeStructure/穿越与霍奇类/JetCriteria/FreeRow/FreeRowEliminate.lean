import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic

namespace FreeRow

variable {A : Type*} [AddCommGroup A]

/-- The edge readings in increasing order of the power used for testing.
    The indices run backwards from the largest coefficient down to zero. -/
def moment (x : A →+ A) (z : ℕ → A) (i : ℕ) := z i + x (z (i+1))

theorem top_down (x : A →+ A) (z : ℕ → A) (l : ℕ)
    (cut : z l = 0) (silent : ∀ i, 0 < i → i < l → moment x z i = 0) :
    ∀ i, 0 < i → i ≤ l → z i = 0 := by
  intro i hi il
  generalize ht : l - i = t
  induction t generalizing i with
  | zero =>
    have eq : i = l := by omega
    rw [eq, cut]
  | succ n ih =>
    have tail : z (i+1) = 0 := ih (i+1) (by omega) (by omega) (by omega)
    simpa [moment, tail] using silent i hi (by omega)

theorem first_coeff (x : A →+ A) (z : ℕ → A) (l : ℕ) (hl : 0 < l)
    (cut : z l = 0) (silent : ∀ i, 0 < i → i < l → moment x z i = 0) :
    z 0 = moment x z 0 := by
  have ht := top_down x z l cut silent 1 (by omega) hl
  simp [moment, ht]

end FreeRow
