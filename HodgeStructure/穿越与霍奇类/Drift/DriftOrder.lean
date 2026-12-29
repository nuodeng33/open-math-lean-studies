import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

noncomputable section
namespace MovingPole
open Finset
variable {A : Type*} [CommRing A] {p q : A} {d : ℕ}

def Relation (d : ℕ) (p q : A) : Prop :=
  ∃ c : ℕ → A, p^d = ∑ i ∈ range d, (p^i * q^(d-i)) * c i

theorem denominatorPower (h : Relation d p q) (n : ℕ) :
    q^(n+1-d) ∣ p^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < d
    · rw [show n+1-d=0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨c,hc⟩ := h
    conv_rhs => rw [show n = d+(n-d) by omega,pow_add,hc,Finset.sum_mul]
    refine Finset.dvd_sum ?_
    intro i hi
    have hi' := mem_range.mp hi
    have e := mul_dvd_mul (ih (i+(n-d)) (by omega)) (dvd_refl (q^(d-i)))
    rw [← pow_add] at e
    have f := (pow_dvd_pow q (show n+1-d ≤ i+(n-d)+1-d+(d-i) by omega)).trans e
    rw [pow_add] at f
    convert dvd_mul_of_dvd_left f (c i) using 1
    ring

theorem shiftedPower (h : Relation d p q) (a : A) (n : ℕ) :
    q^(n+1-d) ∣ (p-q*a)^n := by
  rw [sub_eq_add_neg,← mul_neg,add_pow]
  refine Finset.dvd_sum ?_
  intro i hi
  have hi' := mem_range.mp hi
  rw [mul_pow]
  have e := mul_dvd_mul (denominatorPower h i) (dvd_refl (q^(n-i)))
  rw [← pow_add] at e
  have f := (pow_dvd_pow q (show n+1-d ≤ i+1-d+(n-i) by omega)).trans e
  rw [← mul_assoc (p^i)]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left f _) _

end MovingPole
