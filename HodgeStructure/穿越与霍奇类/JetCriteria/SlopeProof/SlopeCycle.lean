import SlopeNorm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SlopeCycle
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem detect {ι : Type*} (s : Finset ι) (u d : ι → R)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hn : s.Nonempty)
    (small : (∏ i ∈ s, d i) < (2:R)^s.card)
    (lower : (∀ i ∈ s, u i ≤ d i) → (∃ i ∈ s, u i ≠ d i) →
      1 ≤ ∏ i ∈ s, (u i*(d i-u i))) :
    ∃ i ∈ s, d i ≤ u i := by
  by_contra h
  have strict (i) (hi : i ∈ s) : u i < d i :=
    lt_of_not_ge fun bad => h ⟨i,hi,bad⟩
  have hd (i) (hi : i ∈ s) : u i ≤ d i := (strict i hi).le
  obtain ⟨i,hi⟩ := hn
  exact (strict i hi).ne (SlopeNorm.unit s u d hu hd small (lower hd) i hi)

theorem twoCosts {a b c : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hprod : c^2 ≤ a*b) : c+c ≤ a+b := by
  by_contra! h
  have hc : 0 ≤ a+b := add_nonneg ha hb
  have hh := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hc h) hc)
  nlinarith [sq_nonneg (a-b)]

theorem allCosts {ι κ : Type*} (s : Finset ι) (u d : ι → R)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hn : s.Nonempty)
    (small : (∏ i ∈ s, d i) < (2:R)^s.card)
    (lower : (∀ i ∈ s, u i ≤ d i) → (∃ i ∈ s, u i ≠ d i) →
       1 ≤ ∏ i ∈ s, (u i*(d i-u i)))
    (t : Finset κ) (f g : κ → R) (c : R)
    (hf : ∀ j ∈ t, 0 ≤ f j) (hg : ∀ j ∈ t, 0 ≤ g j)
    (pair : ∀ i ∈ s, d i ≤ u i → ∀ j ∈ t, c^2 ≤ f j*g j) :
    (t.card:R)*(c+c) ≤ ∑ j ∈ t, (f j+g j) := by
  obtain ⟨i,hi,h⟩ := detect s u d hu hn small lower
  have step (j) (hj : j ∈ t) :=
    twoCosts (hf j hj) (hg j hj) (pair i hi h j hj)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum step

end SlopeCycle
