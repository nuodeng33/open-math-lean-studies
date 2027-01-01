import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-! Pair flips of sheet choices and their two cosets. -/

namespace KSGroups

open Finset

variable {I : Type*} [DecidableEq I] [Fintype I]

abbrev Signs (I : Type*) := I → ZMod 2

def unitAt (i : I) : Signs I := fun j => if i = j then 1 else 0

def flips (I : Type*) [DecidableEq I] : AddSubgroup (Signs I) :=
  AddSubgroup.closure {v | ∃ i j : I, v = unitAt i + unitAt j}

def parity (I : Type*) [Fintype I] : Signs I →+ ZMod 2 where
  toFun x := ∑ i, x i
  map_zero' := by simp
  map_add' x y := by simp [sum_add_distrib]

theorem parity_unit (i : I) : parity I (unitAt i) = 1 := by
  change (∑ j, if i = j then (1 : ZMod 2) else 0) = 1
  simp

theorem parity_zero : flips I ≤ (parity I).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨i,j,rfl⟩
  change parity I (unitAt i + unitAt j) = 0
  rw [map_add, parity_unit, parity_unit]
  decide

omit [Fintype I] in
theorem scaled_pair (a i : I) (x : ZMod 2) :
    (fun j => x * (unitAt i j + unitAt a j)) ∈ flips I := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases h x with h0 | h1
  · simp only [h0, zero_mul]
    exact (flips I).zero_mem
  · apply AddSubgroup.subset_closure
    refine ⟨i,a, ?_⟩
    funext j
    simp [h1]

theorem parity_generate (a : I) (x : Signs I) (h : parity I x = 0) :
    x ∈ flips I := by
  have eq : ∑ i, (fun j => x i * (unitAt i j + unitAt a j)) = x := by
    funext j
    change (∑ i, (fun t => x i * (unitAt i t + unitAt a t))) j = x j
    rw [Finset.sum_apply]
    simp_rw [mul_add, sum_add_distrib]
    rw [← Finset.sum_mul, show (∑ i, x i) = 0 from h, zero_mul, add_zero]
    simp [unitAt]
  rw [← eq]
  exact (flips I).sum_mem (fun i _ => scaled_pair a i (x i))

theorem same_orbit (a : I) (x y : Signs I) :
    y - x ∈ flips I ↔ parity I y = parity I x := by
  rw [← sub_eq_zero, ← map_sub]
  exact ⟨fun h => parity_zero h, parity_generate a _⟩

theorem two_orbits (a : I) (x : Signs I) :
    (x ∈ flips I ∧ x - unitAt a ∉ flips I) ∨
    (x ∉ flips I ∧ x - unitAt a ∈ flips I) := by
  have eq : x ∈ flips I ↔ parity I x = 0 := ⟨fun h => parity_zero h, parity_generate a x⟩
  rw [same_orbit a, parity_unit, eq]
  exact (show ∀ z : ZMod 2, (z=0 ∧ ¬z=1) ∨ (¬z=0 ∧ z=1) by decide) (parity I x)

end KSGroups