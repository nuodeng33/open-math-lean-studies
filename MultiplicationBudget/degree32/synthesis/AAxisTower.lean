import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace MF25.AAxisTower

open Module

variable {M T : Type*} (I : Type*) {L : Type*}
    [Field M] [Field T] [Field I] [Field L]
    [Algebra I L] [Algebra M I] [Algebra M L] [IsScalarTower M I L]
    [Algebra T I] [Algebra T L] [IsScalarTower T I L]

/-- Both tower laws make [L:I] a common divisor. If the degrees are coprime,
every element of L is a scalar multiple of 1 over I. -/
theorem coprime_recovery (hc : Nat.Coprime (finrank M L) (finrank T L)) :
    finrank I L = 1 ∧ Function.Surjective (algebraMap I L) := by
  have hm : finrank I L ∣ finrank M L :=
    Dvd.intro_left (finrank M I) (finrank_mul_finrank M I L)
  have ht : finrank I L ∣ finrank T L :=
    Dvd.intro_left (finrank T I) (finrank_mul_finrank T I L)
  have hd := Nat.dvd_gcd hm ht
  rw [hc.gcd_eq_one] at hd
  have h := Nat.eq_one_of_dvd_one hd
  refine ⟨h, fun x => ?_⟩
  obtain ⟨c, he⟩ := (finrank_eq_one_iff_of_nonzero' (1 : L) one_ne_zero).mp h x
  exact ⟨c, by simpa [Algebra.smul_def] using he⟩

theorem six_five_recovery (hm : finrank M L = 6) (ht : finrank T L = 5) :
    finrank I L = 1 ∧ Function.Surjective (algebraMap I L) := by
  apply coprime_recovery (M := M) (T := T) I
  rw [hm, ht]
  decide

#print axioms coprime_recovery
#print axioms six_five_recovery

end MF25.AAxisTower
