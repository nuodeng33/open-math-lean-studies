import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SlopeNorm
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

open Finset

theorem box {a b : R} (ha : 0 ≤ a) (hb : a ≤ b) :
    0 ≤ a*(b-a)*2^2 ∧ a*(b-a)*2^2 ≤ b^2 := by
  have h := mul_nonneg ha (sub_nonneg.mpr hb)
  constructor
  · exact mul_nonneg h (sq_nonneg _)
  · nlinarith [sq_nonneg (2*a-b)]

theorem unit {ι : Type*} (s : Finset ι) (u d : ι → R)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hd : ∀ i ∈ s, u i ≤ d i)
    (small : (∏ i ∈ s, d i) < (2:R)^s.card)
    (lower : (∃ i ∈ s, u i ≠ d i) → 1 ≤ ∏ i ∈ s, (u i*(d i-u i))) :
    ∀ i ∈ s, u i = d i := by
  have cap := prod_le_prod₀
    (fun i hi => (box (hu i hi) (hd i hi)).1)
    (fun i hi => (box (hu i hi) (hd i hi)).2)
  rw [prod_mul_distrib,prod_const,prod_pow, ←pow_mul, Nat.mul_comm 2, pow_mul] at cap
  have nonneg : 0 ≤ ∏ i ∈ s, d i :=
    prod_nonneg (fun i hi => le_trans (hu i hi) (hd i hi))
  have gap : (∏ i ∈ s, d i)^2 < ((2:R)^s.card)^2 := by
    nlinarith [mul_pos (sub_pos.mpr small) (add_pos_of_pos_of_nonneg
      (lt_of_le_of_lt nonneg small) nonneg)]
  intro i hi
  by_contra h
  have lo := mul_le_mul_of_nonneg_right (lower ⟨i,hi,h⟩)
    (sq_nonneg ((2:R)^s.card))
  rw [one_mul] at lo
  exact (not_le.mpr gap) (le_trans lo cap)

end SlopeNorm
