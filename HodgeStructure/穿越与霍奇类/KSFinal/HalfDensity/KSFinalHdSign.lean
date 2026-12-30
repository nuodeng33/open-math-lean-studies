import KSFinalHdKnown
import Mathlib.Tactic.Linarith

namespace KSFinal
namespace HalfDensity

open Finset

/-- A base of two already separates signed simple eigenvalues on
disjoint blocks. -/
def weighted : List ℤ → ℤ
  | [] => 0
  | x::xs => x+2*weighted xs

theorem separate_signs (xs : List ℤ) (h : ∀ i ∈ xs, -1 ≤ i ∧ i ≤ 1) :
    weighted xs = 0 ↔ ∀ i ∈ xs, i=0 := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have p := h x (by simp)
    have q := ih (fun i hi => h i (List.mem_cons_of_mem x hi))
    rw [weighted]
    constructor
    · intro e i hi
      rcases List.mem_cons.mp hi with rfl|m
      · omega
      exact q.mp (by omega) _ m
    intro all
    rw [all x (by simp),q.mpr (fun i hi => all i (List.mem_cons_of_mem x hi))]
    decide

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

def perp (B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) (A : Subspace ℚ E) :=
  {x | ∀ y ∈ A, B x y = 0}

theorem isotropic (B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) (symm : ∀ x y, B x y = B y x)
    (A : Subspace ℚ E) (h : ∀ x ∈ perp B A, B x x = 0) :
    ∀ x ∈ perp B A, ∀ y ∈ perp B A, B x y = 0 := by
  intro x hx y hy
  have add : x+y ∈ perp B A := by
    intro u hu
    simp [hx _ hu,hy _ hu]
  have a := h _ add
  simp only [map_add,LinearMap.add_apply,h x hx,h y hy,symm y x] at a
  linarith

/-- Any nondegenerate enlargement of a coisotropic subspace must
already be the whole space. -/
theorem enlargement (A L : Subspace ℚ E)
    (b : E ≃ₗ[ℚ] Module.Dual ℚ E) (p : A ≤ L)
    (co : ∀ x, (∀ y ∈ A, b x y = 0) → x ∈ A)
    (reg : ∀ x ∈ L, (∀ y ∈ L, b x y = 0) → x = 0) :
    L = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro η h
  obtain ⟨x,rfl⟩ := b.surjective η
  have s := (Submodule.mem_dualAnnihilator _).mp h
  have r := p (co x (fun y a => s y (p a)))
  rw [reg _ r s,map_zero]
  exact Submodule.zero_mem _

end HalfDensity
end KSFinal
