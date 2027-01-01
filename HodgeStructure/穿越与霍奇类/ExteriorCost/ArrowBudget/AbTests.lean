import AbFlows
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ArrowBudget
open Finset

def pt (x y : ℚ) : ℤ := if x = y then 1 else 0
def Nodes (L : Table) (X : Finset ℚ) : Prop := ∀ s ∈ L, s.1 ∈ X ∧ s.2 ∈ X
def goal (a b : ℤ) (u : ℚ → ℤ) := (a+b)*u (1/2) - a*u (1/4) - b*u (3/4)
def Fits (a b r : ℤ) (L : Table) : Prop :=
  (∀ s ∈ L, valid s) ∧ mass L degree = -r ∧
    ∀ x, mass L (flow (pt x)) = goal a b (pt x)

theorem points (L : Table) : ∃ X, Nodes L X ∧ (1/2:ℚ) ∈ X ∧ (1/4:ℚ) ∈ X ∧ (3/4:ℚ) ∈ X := by
  induction L with
  | nil => exact ⟨{1/2,1/4,3/4}, by simp [Nodes]⟩
  | cons s L ih =>
    obtain ⟨X,h,i,j,k⟩ := ih
    refine ⟨insert s.1 (insert s.2 X),?_, mem_insert_of_mem <| mem_insert_of_mem i,
      mem_insert_of_mem <| mem_insert_of_mem j, mem_insert_of_mem <| mem_insert_of_mem k⟩
    intro t ht
    rcases List.mem_cons.mp ht with e|e
    · subst t; simp
    · exact ⟨mem_insert_of_mem <| mem_insert_of_mem (h t e).1,
             mem_insert_of_mem <| mem_insert_of_mem (h t e).2⟩

theorem repro (x : ℚ) (u : ℚ → ℤ) {X : Finset ℚ} (h : x ∈ X) :
    ∑ y ∈ X, pt y x * u y = u x := by
  rw [sum_eq_single_of_mem x h]
  · simp [pt]
  · intro y _ n; simp [pt,n]

theorem expand (L : Table) (u : ℚ → ℤ) {X : Finset ℚ} (h : Nodes L X) :
    ∑ y ∈ X, mass L (flow (pt y)) * u y = mass L (flow u) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    obtain ⟨i,j⟩ := h s (by simp)
    have k : Nodes L X := fun t e => h t (List.mem_cons_of_mem _ e)
    simp only [mass_cons,add_mul,sum_add_distrib,ih k]
    congr 1
    unfold flow
    simp_rw [sub_mul, sum_sub_distrib, repro _ u j, repro _ u i]

theorem test {L : Table} {a b r : ℤ} (h : Fits a b r L) (u : ℚ → ℤ) :
    mass L (flow u) = goal a b u := by
  obtain ⟨X,H,i,j,k⟩ := points L
  rw [← expand L u H]
  simp_rw [h.2.2]
  unfold goal
  simp_rw [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, repro _ u i, repro _ u j, repro _ u k]

end ArrowBudget

