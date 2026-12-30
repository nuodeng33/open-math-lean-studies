import FolioBezout
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Folio
open Finset
variable {I : Type*} [DecidableEq I]

def twist (b : I → ℚ) (P : Finset I → ℚ) (U : Finset I) :=
  ∑ V ∈ U.powerset, (∏ j ∈ V, b j) * P (U \ V)

def valid (J : Finset I) (b : I → ℚ) (P : Finset I → ℚ) :=
  ∀ U ⊆ J, Whole (twist b P U)

def upper (j : I) (b : I → ℚ) (P : Finset I → ℚ) (U : Finset I) : ℚ :=
  P (insert j U) + b j * P U

theorem twist_empty (b : I → ℚ) (P : Finset I → ℚ) :
    twist b P ∅ = P ∅ := by simp [twist]

theorem twist_split (b : I → ℚ) (P : Finset I → ℚ) {U : Finset I} {j : I}
    (h : j ∉ U) : twist b P (insert j U) = twist b (upper j b P) U := by
  unfold twist
  rw [sum_powerset_insert h,←sum_add_distrib]
  apply sum_congr rfl
  intro V hv
  have hj : j ∉ V := notMem_mono (mem_powerset.mp hv) h
  have h1 : insert j U \ V = insert j (U \ V) := by
    ext i
    by_cases hi : i = j
    · subst i
      simp [hj]
    · simp [hi]
  have h2 : insert j U \ insert j V = U \ V := by
    ext i
    by_cases hi : i = j
    · subst i
      simp [h]
    · simp [hi]
  rw [h1,h2,prod_insert hj,upper]
  ring

theorem restrict (b : I → ℚ) (P : Finset I → ℚ) {J : Finset I} {j : I}
    (h : j ∉ J) : valid (insert j J) b P ↔
       valid J b P ∧ valid J b (upper j b P) := by
  constructor
  · intro hP
    refine ⟨fun U hU => hP U (hU.trans (subset_insert _ _)),?_⟩
    intro U hU
    rw [←twist_split b P (notMem_mono hU h)]
    exact hP _ (insert_subset_insert j hU)
  · rintro ⟨a,c⟩ U hU
    by_cases hm : j ∈ U
    · have he : U.erase j ⊆ J := by
        intro i hi
        exact (mem_insert.mp (hU (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
      have e := c _ he
      rw [←twist_split b P (notMem_erase _ _),insert_erase hm] at e
      exact e
    · apply a
      intro i hi
      exact (mem_insert.mp (hU hi)).resolve_left (by rintro rfl; contradiction)

end Folio
