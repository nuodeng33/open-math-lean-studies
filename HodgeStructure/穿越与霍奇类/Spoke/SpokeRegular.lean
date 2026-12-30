import CrestDepth
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.NormNum.Prime

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R] {x y : R}

theorem remove_last (hx : x ≠ 0) (hy : IsRelPrime x y) (n : ℕ) {a b : R}
    (h : x*a + y^n*b ∈ pair x y ^ (n+1)) :
    a ∈ pair x y ^ n ∧ b ∈ pair x y := by
  obtain ⟨c,hc,d,he⟩ := step n h
  have hs : y^n*(b-y*d) = x*(c-a) := by
    rw [pow_succ] at he
    linear_combination he
  have hh := hy.pow_right.dvd_of_dvd_mul_left (show x ∣ y^n*(b-y*d) from ⟨_,hs⟩)
  obtain ⟨t,ht⟩ := hh
  rw [ht,mul_left_comm] at hs
  have hz := mul_left_cancel₀ hx hs
  constructor
  · rw [show a = c - y^n*t by rw [hz]; ring]
    exact (pair x y ^ n).sub_mem hc (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (second x y) _))
  · rw [sub_eq_iff_eq_add.mp ht]
    exact (pair x y).add_mem (Ideal.mul_mem_right _ _ (first _ _))
      (Ideal.mul_mem_right _ _ (second _ _))

theorem graded (hx : x ≠ 0) (hy : IsRelPrime x y) {n : ℕ} {t : ℕ → R}
    (ht : slice x y n t ∈ pair x y ^ (n+1)) : ∀ i ≤ n, t i ∈ pair x y := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simpa [slice] using ht
  | succ n ih =>
    rw [staircase] at ht
    obtain ⟨ha,hb⟩ := remove_last hx hy (n+1) ht
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · exact hb
    · exact ih ha i (Nat.le_of_lt_succ hi)

theorem rel_content (hx : x ≠ 0) (hy : IsRelPrime x y) {n : ℕ} (hn : 0 < n)
    {I : Ideal R} (hI : I ≤ pair x y ^ (n+1)) :
    coefficients (relations (powers x y n) I) = pair x y := by
  apply le_antisymm _ (adjacent hn x y I)
  apply min_ideal.mpr
  intro v hv i
  obtain ⟨t,he,hh⟩ := index_read x y n v
  have ha : read (powers x y n) v ∈ pair x y ^ (n+1) := hI hv
  rw [he] at ha
  rw [← hh i]
  exact graded hx hy ha _ (Nat.le_of_lt_succ i.isLt)

end
end LocalArity
