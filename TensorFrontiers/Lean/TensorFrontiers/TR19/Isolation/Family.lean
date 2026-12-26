module

public import TensorFrontiers.TR19.Isolation.Gap
public import TensorFrontiers.TR19.Formula
public import Mathlib.Order.PiLex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.FinRange

/-!
# The dimension-dependent integer polynomial

Use lexicographic order for tensor coefficients, and mode followed by
coordinate for the unit vectors. The construction uses the integer part of
elimination alone. Root lifting appears only in its correctness proof.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open TensorFrontiers.Exact Polynomial
open scoped Polynomial Classical

namespace TensorFrontiers.TR19.Isolation

variable {d : ℕ} (n : Fin d → ℕ)

def tensorOrder : List (Slot n) :=
  ((Finset.univ : Finset (Lex (Index n))).sort (· ≤ ·)).map fun a => TR19.coeff n (ofLex a)

def inputOrder : List (Slot n) :=
  (List.finRange d).flatMap fun i => (List.finRange (n i)).map fun j => coord n ⟨i,j⟩

theorem mem_tensorOrder (i : Slot n) :
    i ∈ tensorOrder n ↔ ∃ a, TR19.coeff n a = i := by
  rw [tensorOrder, List.mem_map]
  constructor
  · rintro ⟨a, -, h⟩
    exact ⟨ofLex a, h⟩
  · rintro ⟨a, h⟩
    exact ⟨toLex a, by simp, h⟩

theorem mem_inputOrder (i : Slot n) :
    i ∈ inputOrder n ↔ ∃ e, coord n e = i := by
  simp only [inputOrder, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, j, h⟩
    exact ⟨⟨k,j⟩, h⟩
  · rintro ⟨⟨k,j⟩, h⟩
    exact ⟨k, j, h⟩

/-- The polynomials compared before eliminating any coordinate. -/
def inputPolynomials : Finset (ZPoly (Slot n)) :=
  merge (collect (factor n)) {testForm n}

/-- Eliminate all input coordinates, add the Frobenius equation,
then eliminate the tensor coefficients, retaining just the level. -/
def family : Finset ℤ[X] :=
  (eliminate (tensorOrder n)
    (merge {sphere n} (eliminate (inputOrder n) (inputPolynomials n)))).image
    (univariate (level n))

/-- Removing zero polynomials before multiplying preserves every genuine
root and makes the product nonzero. -/
def polynomial : ℤ[X] := ∏ p ∈ (family n).erase 0, p

theorem polynomial_ne : polynomial n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => (Finset.mem_erase.mp hp).1

private def orderedInner : Test (Slot n) :=
  (Test.eqZero (sphere n)).both (Test.everyBlock (inputOrder n) (checks n))

private def ordered : Test (Slot n) := Test.someBlock (tensorOrder n) (orderedInner n)

private theorem innerSound : (orderedInner n).Sound :=
  (Test.eqZero_sound _).both ((checks_sound n).everyBlock _)

private theorem sound : (ordered n).Sound := (innerSound n).someBlock _

private theorem orderedInner_iff (u : Slot n → ℝ) :
    (orderedInner n).accepts u ↔ (inner n).accepts u := by
  simp only [orderedInner, inner, Test.both, Test.everyBlock_iff (checks_sound n),
    Test.Fixed, mem_inputOrder, mem_labels]

private theorem ordered_iff (u : Slot n → ℝ) :
    (ordered n).accepts u ↔ (table n).accepts u := by
  rw [ordered, table, Test.someBlock_iff (innerSound n), Test.someBlock_iff (inner_sound n)]
  simp only [Test.Fixed, mem_tensorOrder, mem_labels, orderedInner_iff]

private theorem ordered_polynomials : (ordered n).polynomials (level n) = family n := by
  rw [Test.polynomials, ordered, some_guards, orderedInner, both_guards, every_guards,
    checks, implies_guards, each_guards]
  rfl

theorem polynomial_root (hn : ∀ i, 0 < n i) :
    (polynomial n).eval₂ (Int.castRingHom ℝ) (tau n ^ 2) = 0 := by
  have h (s : ℝ) : (ordered n).accepts (axis (level n) s) ↔ tau n ^ 2 ≤ s :=
    (ordered_iff n _).trans (selected n hn s)
  obtain ⟨p, hp, hne, he⟩ := Test.integer_root (sound n) h
  rw [ordered_polynomials] at hp
  change eval₂RingHom (Int.castRingHom ℝ) (tau n ^ 2) (polynomial n) = 0
  rw [polynomial, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hp⟩) he

end TensorFrontiers.TR19.Isolation
