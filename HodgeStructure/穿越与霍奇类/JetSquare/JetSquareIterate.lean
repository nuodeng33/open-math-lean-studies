import JetSquareRemainder

namespace JetSquare

open Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem nested {l : ℕ} {p : ℚ[X]} (hp : Root l p) (b t g v : R) (hu : b*t=1) :
    ∃ x y : R, form b g v ^ l =
      changed l p b t g v * x + g^(2*l^2+4*l)*y := by
  rw [show 2*l^2+4*l = (2*l+4)*l by ring]
  exact power_remainder l _ (high hp b t g v hu)

theorem all_inputs (R : Type*) [CommRing R] [Algebra ℚ R] (l : ℕ) :
    ∃ p : ℚ[X], p.natDegree ≤ l ∧ p.coeff 0 = 1 ∧
      ∀ b t g v : R, b*t = 1 → ∃ x y : R, form b g v ^ l =
        changed l p b t g v * x + g^(2*l^2+4*l)*y := by
  obtain ⟨p,hp⟩ := approximate l
  exact ⟨p,hp.1,hp.2.1,nested hp⟩

end JetSquare
