import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

namespace PFStar
open Equiv

variable {α M : Type} [DecidableEq α] [AddCommGroup M]
  (H : AddSubgroup M) (x : Perm α → M) (z : α)

def probe : Prop := ∀ π i, i ≠ z → x π + x (π * swap z i) ∈ H

theorem allTranspositions (e : probe H x z) (π : Perm α) (i j : α) (ij : i ≠ j) :
    x π + x (π * swap i j) ∈ H := by
  by_cases iz : i=z
  · subst i
    exact e π j (Ne.symm ij)
  by_cases jz : j=z
  · subst j
    rw [swap_comm]
    exact e π i ij
  have a := e π i iz
  have b := e (π * swap z i) j jz
  have c := e (π * swap z i * swap z j) i iz
  have t : swap z i * swap z j * swap z i = swap i j := by
    rw [swap_comm z j,swap_mul_swap_mul_swap jz (Ne.symm ij)]
  have eq : π * swap z i * swap z j * swap z i = π * swap i j := by
    rw [mul_assoc π,mul_assoc π,t]
  rw [eq] at c
  convert H.add_mem (H.sub_mem a b) c using 1
  abel

/-- The designated edge i,j is unoriented in the initial matching. -/
def fixedPair : Prop := ∃ i j, i ≠ j ∧ ∀ π : Perm α, x (π * swap i j) = x π

theorem twice (e : probe H x z) (f : fixedPair x) (π : Perm α) :
    x π + x π ∈ H := by
  obtain ⟨i,j,ij,hi⟩ := f
  have h := allTranspositions H x z e π i j ij
  rwa [hi] at h

variable [Finite α]

theorem difference (e : probe H x z) (f : fixedPair x) (π τ : Perm α) :
    x π - x τ ∈ H := by
  have d (σ : Perm α) : x (τ * σ) - x τ ∈ H := by
    refine Perm.swap_induction_on' σ ?_ ?_
    · simp
    intro δ i j ij ih
    have h := allTranspositions H x z e (τ * δ) i j ij
    have h' := twice H x z e f (τ * δ)
    rw [←mul_assoc]
    convert H.add_mem (H.sub_mem h h') ih using 1
    abel
  simpa using d (τ⁻¹ * π)

theorem criterion (f : fixedPair x) :
    probe H x z ↔ ∃ c : M, c+c ∈ H ∧ ∀ π, x π-c ∈ H := by
  constructor
  · intro h
    exact ⟨x 1,twice H x z h f 1,fun π => difference H x z h f π 1⟩
  · rintro ⟨c,h2,hd⟩ π i _
    convert H.add_mem (H.add_mem (hd π) (hd (π * swap z i))) h2 using 1
    abel

theorem kernel (f : fixedPair x) :
    (∀ π i, i ≠ z → x π + x (π * swap z i) = 0) ↔
    ∃ c : M, c+c=0 ∧ ∀ π, x π=c := by
  simpa [probe,sub_eq_zero] using criterion (⊥ : AddSubgroup M) x z f

end PFStar
