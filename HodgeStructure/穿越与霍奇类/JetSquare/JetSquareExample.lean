import JetSquareTarget

namespace JetSquare

theorem equality_example {u : ℕ} (hu : 2 ≤ u) :
    2*(2*u^2-3+3) = (2*u)^2 ∧ (2*u)^2 < 2*(2*u^2-3+1+3) := by
  have hk : 3 ≤ 2*u^2 := by nlinarith
  constructor <;> nlinarith [Nat.sub_add_cancel hk]

theorem scalar_rem {R : Type*} [CommRing R] (x s u : R) (m : ℕ) :
    ∃ B : R, (u*s)^m = (u*s+x^(2*m))*B + (-1 : R)^m*x^(2*m^2) := by
  obtain ⟨b,hb⟩ := sub_dvd_pow_sub_pow (u*s) (-(x^(2*m))) m
  rw [sub_neg_eq_add,neg_eq_neg_one_mul _,mul_pow (-1 : R),← pow_mul x] at hb
  refine ⟨b,?_⟩
  rw [sub_eq_iff_eq_add.mp hb]
  ring

end JetSquare
