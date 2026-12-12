import Mathlib.Tactic
import Mathlib.RingTheory.EuclideanDomain

namespace MF25.ReflectionFreeFinite

variable {K : Type*} [Field K]

theorem vanishing_W [CharZero K] (x W k : K)
    (hx : x * (W - k * x) = 0) (hw : W - (5 / 3) * k * x = 0) : W = 0 := by
  rcases mul_eq_zero.mp hx with h | h
  · simpa [h] using hw
  · linear_combination (5 * h - 3 * hw) / 2

/-- The second coordinate is not needed once a common scalar exists. -/
theorem proportional_at_zero (F G P k l : K)
    (ht : ∃ t : K, F = t * k ∧ G = t * l ∧ -P = t * (2 * k * l))
    (hk : k = 0) : F = 0 ∧ P = 0 := by
  obtain ⟨t, hf, _, hp⟩ := ht
  exact ⟨by simpa [hk] using hf, by simpa [hk] using hp⟩

open Polynomial
open scoped Classical

/-- Positive gcd degree alone forces the constant to vanish. Cancellation
then leaves the quotient T / gcd(T,D) coprime to the reduced D. -/
theorem gcd_reduction (T D P : K[X]) (c : K)
    (hdeg : 1 ≤ (GCDMonoid.gcd T D).natDegree) (hd : T ∣ D * P + C c) :
    c = 0 ∧ T / GCDMonoid.gcd T D ∣ P := by
  let g := GCDMonoid.gcd T D
  have hn : g ≠ 0 := by
    intro h
    change 1 ≤ g.natDegree at hdeg
    simp [h] at hdeg
  have ht : g ∣ T := gcd_dvd_left _ _
  have hg : g ∣ D := gcd_dvd_right _ _
  have hr : g ∣ C c := by
    simpa only [add_sub_cancel_left] using dvd_sub (ht.trans hd) (dvd_mul_of_dvd_left hg P)
  have hc : c = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hr (C_ne_zero.mpr hne)
    rw [natDegree_C] at hle
    exact (not_le_of_gt (show 0 < g.natDegree from hdeg)) hle
  rw [hc, map_zero, add_zero] at hd
  have hcop : IsCoprime (T / g) (D / g) := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hn
  refine ⟨hc, hcop.dvd_of_dvd_mul_left ?_⟩
  apply (mul_dvd_mul_iff_left hn).mp
  rw [EuclideanDomain.mul_div_cancel' hn ht, ← mul_assoc, EuclideanDomain.mul_div_cancel' hn hg]
  exact hd

#print axioms vanishing_W
#print axioms proportional_at_zero
#print axioms gcd_reduction

end MF25.ReflectionFreeFinite
