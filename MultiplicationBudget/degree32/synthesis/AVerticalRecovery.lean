import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.AVerticalRecovery

open Module

/-- The common intermediate degree divides both 10 and 13. -/
theorem ten_thirteen_recovery {M T : Type*} (I : Type*) {L : Type*}
    [Field M] [Field T] [Field I] [Field L]
    [Algebra I L] [Algebra M I] [Algebra M L] [IsScalarTower M I L]
    [Algebra T I] [Algebra T L] [IsScalarTower T I L]
    (hm : finrank M L = 10) (ht : finrank T L = 13) :
    finrank I L = 1 ∧ Function.Surjective (algebraMap I L) := by
  have dm : finrank I L ∣ 10 :=
    Dvd.intro_left (finrank M I) ((finrank_mul_finrank M I L).trans hm)
  have dt : finrank I L ∣ 13 :=
    Dvd.intro_left (finrank T I) ((finrank_mul_finrank T I L).trans ht)
  have hd : finrank I L = 1 := Nat.eq_one_of_dvd_one (Nat.dvd_gcd dm dt)
  refine ⟨hd, fun x => ?_⟩
  obtain ⟨c, he⟩ := (finrank_eq_one_iff_of_nonzero' (1 : L) one_ne_zero).mp hd x
  exact ⟨c, by simpa [Algebra.smul_def] using he⟩

variable {K : Type*} [Field K] [CharZero K] {l a : K}

omit [CharZero K] in
theorem recover_slope {S14 j : K} (hj : j = 4*l^2 - 3*a + S14) :
    3*a = 4*l^2 + S14 - j := by
  linear_combination hj

theorem degree_ten_term (ha : a = (4/3)*l^2) :
    8*a*(14*a^4 + 140*a^3*l^2 + 140*a^2*l^4 + 28*a*l^6 + l^8) =
      1719328/243*l^10 := by
  rw [ha]
  ring

theorem degree_thirteen_term (ha : a = (4/3)*l^2) :
    64*a^2*l*(112*a^4 + 133*a^3*l^2 - 245*a^2*l^4 - 133*a*l^6 - 10*l^8) =
      3844096/729*l^13 := by
  rw [ha]
  ring

/-- Leading terms along the chart after back-substitution of S6 and S4. -/
theorem chart_leading_terms (ha : a = 4*l^2/3) :
    8*a*(14*a^4 + 140*a^3*l^2 + 140*a^2*l^4 + 28*a*l^6 + l^8)/2 =
      859664*l^10/243 ∧
    -8*a*l*(630*a^5 + 2940*a^4*l^2 + 2100*a^3*l^4 + 168*a^2*l^6 -
      39*a*l^8 - 2*l^10) = -4944704*l^13/27 := by
  constructor
  · rw [degree_ten_term (show a = (4/3)*l^2 by rw [ha]; ring)]
    ring
  · rw [ha]
    ring

#print axioms ten_thirteen_recovery
#print axioms recover_slope
#print axioms degree_ten_term
#print axioms degree_thirteen_term
#print axioms chart_leading_terms

end MF25.AVerticalRecovery
