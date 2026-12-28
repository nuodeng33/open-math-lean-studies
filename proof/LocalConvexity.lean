module
public import Std

@[expose] public section

/-!
MultiplicationBudget/general-degree/TYPICAL-COST.md §§2–3 at
084c682fdabdd61b3dacb44b6bfecb195a22f322. Conditional arithmetic only.

Interpret Gap m r as nonemptiness of the complement of the relative
closure of exact degree-r outputs at budget m. This file neither supplies
the geometric inputs below nor asserts either open conjecture.
-/

set_option autoImplicit false

namespace MF25.LocalConvexity

variable {Gap : Nat → Nat → Prop} {d : Nat → Nat}

/-- Exactly the property of the greatest gap-free degree, without
    assuming downward closure of the attainable degrees. -/
def MaximumAt (Gap : Nat → Nat → Prop) (d : Nat → Nat) (m : Nat) : Prop :=
  ¬ Gap m (d m) ∧ ∀ r, ¬ Gap m r → r ≤ d m

/-- Independent geometric obligations. No assertion about gaps at 32, 44 or 56. -/
structure Inputs (Gap : Nat → Nat → Prop) (d : Nat → Nat) : Prop where
  maximum : ∀ m, 5 ≤ m → m ≤ 8 → MaximumAt Gap d m
  covered20 : ¬ Gap 5 20
  covered30 : ¬ Gap 6 30
  covered42 : ¬ Gap 7 42
  covered55 : ¬ Gap 8 55
  missing31 : Gap 6 31
  missing43 : Gap 7 43
  upper : ∀ m, 5 ≤ m → m ≤ 8 → ∀ r, 12 * m - 40 < r → Gap m r

open Classical in
noncomputable def bit (P : Prop) : Nat := if P then 1 else 0

theorem bit_spec (P : Prop) : (P ∧ bit P = 1) ∨ (¬ P ∧ bit P = 0) := by
  by_cases h : P
  · exact .inl ⟨h, by simp [bit, h]⟩
  · exact .inr ⟨h, by simp [bit, h]⟩

theorem two_candidates {m lo hi : Nat} (hm : MaximumAt Gap d m)
    (lower : ¬ Gap m lo) (upper : ∀ r, hi < r → Gap m r)
    (middle : ∀ r, lo < r → r < hi → Gap m r) :
    d m = hi - (hi - lo) * bit (Gap m hi) := by
  have hl := hm.2 lo lower
  have hu : d m ≤ hi := Nat.le_of_not_gt fun h => hm.1 (upper _ h)
  rcases bit_spec (Gap m hi) with ⟨gap, b⟩ | ⟨full, b⟩
  · have ne : d m ≠ hi := fun e => hm.1 (e.symm ▸ gap)
    have small : d m ≤ lo := Nat.le_of_not_gt fun h =>
      hm.1 (middle _ h (by omega))
    rw [b, Nat.mul_one]
    omega
  · have := hm.2 hi full
    rw [b, Nat.mul_zero]
    omega

theorem degrees (h : Inputs Gap d) :
    d 5 = 20 ∧ d 6 = 32 - 2 * bit (Gap 6 32) ∧
    d 7 = 44 - 2 * bit (Gap 7 44) ∧ d 8 = 56 - bit (Gap 8 56) := by
  have m5 := h.maximum 5 (by decide) (by decide)
  have hu : d 5 ≤ 20 := Nat.le_of_not_gt fun k =>
    m5.1 (h.upper 5 (by decide) (by decide) _ k)
  refine ⟨Nat.le_antisymm hu (m5.2 20 h.covered20), ?_, ?_, ?_⟩
  · apply two_candidates (hi := 32) (h.maximum 6 (by decide) (by decide))
      h.covered30 (h.upper 6 (by decide) (by decide))
    intro r a b
    have : r = 31 := by omega
    exact this.symm ▸ h.missing31
  · apply two_candidates (hi := 44) (h.maximum 7 (by decide) (by decide))
      h.covered42 (h.upper 7 (by decide) (by decide))
    intro r a b
    have : r = 43 := by omega
    exact this.symm ▸ h.missing43
  · simpa using two_candidates (hi := 56) (h.maximum 8 (by decide) (by decide))
      h.covered55 (h.upper 8 (by decide) (by decide)) (by intros; omega)

theorem first_iff (h : Inputs Gap d) :
    (2 * d 6 ≤ d 5 + d 7 ↔ 2 * bit (Gap 6 32) ≥ bit (Gap 7 44)) ∧
    (2 * d 6 ≤ d 5 + d 7 ↔ (Gap 7 44 → Gap 6 32)) := by
  obtain ⟨e5, e6, e7, _⟩ := degrees h
  by_cases a : Gap 6 32 <;>
    by_cases b : Gap 7 44 <;>
    simp [e5, e6, e7, bit, a, b]

theorem second_iff (h : Inputs Gap d) :
    (2 * d 7 ≤ d 6 + d 8 ↔ 4 * bit (Gap 7 44) ≥ 2 * bit (Gap 6 32) + bit (Gap 8 56)) ∧
    (2 * d 7 ≤ d 6 + d 8 ↔ (Gap 6 32 ∨ Gap 8 56 → Gap 7 44)) := by
  obtain ⟨_, e6, e7, e8⟩ := degrees h
  by_cases a : Gap 6 32 <;>
    by_cases b : Gap 7 44 <;>
    by_cases c : Gap 8 56 <;>
    simp [e6, e7, e8, bit, a, b, c]

theorem simultaneous_iff (h : Inputs Gap d) :
    (2 * d 6 ≤ d 5 + d 7 ∧ 2 * d 7 ≤ d 6 + d 8) ↔
    bit (Gap 6 32) = bit (Gap 7 44) ∧ bit (Gap 7 44) ≥ bit (Gap 8 56) := by
  rw [(first_iff h).1, (second_iff h).1]
  have := bit_spec (Gap 6 32)
  have := bit_spec (Gap 7 44)
  have := bit_spec (Gap 8 56)
  omega

theorem triples_iff (h : Inputs Gap d) :
    (2 * d 6 ≤ d 5 + d 7 ∧ 2 * d 7 ≤ d 6 + d 8) ↔
    (d 6, d 7, d 8) = (32, 44, 56) ∨ (d 6, d 7, d 8) = (30, 42, 56) ∨
      (d 6, d 7, d 8) = (30, 42, 55) := by
  obtain ⟨e5, e6, e7, e8⟩ := degrees h
  have := bit_spec (Gap 6 32)
  have := bit_spec (Gap 7 44)
  have := bit_spec (Gap 8 56)
  simp only [Prod.mk.injEq]
  omega

#print axioms bit_spec
#print axioms two_candidates
#print axioms degrees
#print axioms first_iff
#print axioms second_iff
#print axioms simultaneous_iff
#print axioms triples_iff

end MF25.LocalConvexity
