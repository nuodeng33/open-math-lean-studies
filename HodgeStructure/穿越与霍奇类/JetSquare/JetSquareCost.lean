import JetSquareSphere

namespace JetSquare

open Polynomial

theorem cost (l : ℕ) (hl : 0 < l) :
    4*l+4 ≤ 8*l ∧ 6*l+2 ≤ 8*l ∧ 2*l+2 ≤ 8*l := by omega

theorem smooth_budget {l k : ℕ} (hl : 0 < l)
    (hk : k+1 ≤ l^2) (min : (l-1)^2 < k+1) :
    k+2 ≤ 2*l^2+4*l ∧ (8*l)^2 ≤ 256*(k+1) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  subst l
  simp only [Nat.succ_sub_one] at min
  constructor <;> nlinarith

theorem combined (R : Type*) [CommRing R] [Algebra ℚ R] {l k : ℕ} (hl : 0 < l)
    (hk : k+1 ≤ l^2) (min : (l-1)^2 < k+1) :
    (∃ p : ℚ[X], p.natDegree ≤ l ∧ p.coeff 0 = 1 ∧
      ∀ b t g v : R, b*t = 1 → ∃ x y : R, form b g v ^ l =
        changed l p b t g v * x + g^(2*l^2+4*l)*y) ∧
    (4*l+4 ≤ 8*l ∧ 6*l+2 ≤ 8*l ∧ 2*l+2 ≤ 8*l) ∧
    k+2 ≤ 2*l^2+4*l ∧ (8*l)^2 ≤ 256*(k+1) :=
  ⟨all_inputs R l,cost l hl,smooth_budget hl hk min⟩

end JetSquare
