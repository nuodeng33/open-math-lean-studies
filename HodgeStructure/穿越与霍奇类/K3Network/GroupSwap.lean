import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Basic

/-! A full orbit for a fixed sum requires one block if blocks may be
chosen independently. -/

namespace KSGroups

open Finset

variable {I A J : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] [DecidableEq J]

def patch (b : I → J) (i : I) (x y : I → A) : I → A :=
  fun k => if b k = b i then x k else y k

omit [Fintype I] [AddCommGroup A] in
theorem swap_patch (b : I → J) (i j : I) (h : b j ≠ b i) (x : I → A) :
    patch b i (x ∘ Equiv.swap i j) x = Function.update x i (x j) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [patch]
  by_cases hj : k = j
  · subst k
    simp [patch, h, hk]
  simp [patch, Function.update_of_ne hk, Equiv.swap_apply_of_ne_of_ne hk hj]

theorem rigid_update (i : I) (x : I → A) (a : A)
    (h : ∑ k, Function.update x i a k = ∑ k, x k) :
    a = x i := by
  have hs : ∑ k ∈ univ.erase i, Function.update x i a k = ∑ k ∈ univ.erase i, x k := by
    refine sum_congr rfl ?_
    intro k hk
    exact Function.update_of_ne (mem_erase.mp hk).1 _ _
  rw [← add_sum_erase univ _ (mem_univ i), Function.update_self, hs,
    ← add_sum_erase univ x (mem_univ i)] at h
  exact add_right_cancel h

theorem one_group (x : I → A) (hx : Function.Injective x) (b : I → J)
    (P : (I → A) → Prop)
    (orb : ∀ σ : Equiv.Perm I, P (x ∘ σ))
    (join : ∀ y z : I → A, P y → P z → ∀ i, P (patch b i y z))
    (fixed : ∀ y : I → A, P y → ∑ i, y i = ∑ i, x i) :
    ∀ i j, b j = b i := by
  intro i j
  by_contra h
  have q := join _ x (orb (Equiv.swap i j)) (orb (Equiv.refl I)) i
  rw [swap_patch b i j h] at q
  have eq := hx (rigid_update i x (x j) (fixed _ q))
  exact h (congrArg b eq)

end KSGroups