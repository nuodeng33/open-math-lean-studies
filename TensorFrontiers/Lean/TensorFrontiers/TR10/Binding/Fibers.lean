module

public import TensorFrontiers.TR10.Binding.Permute
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! When every two-by-two minor of every weighted slice is zero,
the tensor is either zero or a single power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Set
open scoped Classical

namespace TensorFrontiers.TR10.Binding

variable {d n r : ℕ}

def entry (T : Tensor d n) (i k : Fin d) (w : Word d n) (x y : Fin n) : ℂ :=
  T (Function.update (Function.update w i x) k y)

theorem entry_symm {T : Tensor d n} (hs : Symmetric T)
    (i k : Fin d) (h : k ≠ i) (w : Word d n) (x y : Fin n) :
    entry T i k w x y = entry T i k w y x := by
  have he : Function.update (Function.update w i x) k y ∘ Equiv.swap i k =
      Function.update (Function.update w i y) k x := by
    funext t
    rw [Function.comp_apply]
    by_cases ht : t = i
    · subst t
      simp [h.symm]
    by_cases hk : t = k
    · subst t
      simp [h.symm]
    rw [Equiv.swap_apply_of_ne_of_ne ht hk, Function.update_of_ne hk,
      Function.update_of_ne hk, Function.update_of_ne ht, Function.update_of_ne ht]
  unfold entry
  rw [← he, hs]

def weighted (T : Tensor d n) (i k : Fin d) (c : Tensor d n) (x y : Fin n) : ℂ :=
  ∑ w, c w * entry T i k w x y

def unitWord (w : Word d n) : Tensor d n := fun b => if b = w then 1 else 0

theorem weighted_unit (T : Tensor d n) (i k : Fin d) (w : Word d n) (x y : Fin n) :
    weighted T i k (unitWord w) x y = entry T i k w x y := by
  simp [weighted, unitWord]

theorem weighted_add (T : Tensor d n) (i k : Fin d) (u v : Tensor d n) (x y : Fin n) :
    weighted T i k (u + v) x y = weighted T i k u x y + weighted T i k v x y := by
  simp only [weighted, Pi.add_apply, add_mul, sum_add_distrib]

def Vanish (T : Tensor d n) (i k : Fin d) : Prop :=
  ∀ (c : Tensor d n) (t x y : Fin n),
    weighted T i k c t t * weighted T i k c x y =
      weighted T i k c x t * weighted T i k c t y

theorem symBorder_or_vanish {T : Tensor d n} (hd : 3 ≤ d) (hT : Border T 2)
    (hs : Symmetric T) (i k : Fin d) (hi : k ≠ i) : SymBorder T 2 ∨ Vanish T i k := by
  by_cases hv : Vanish T i k
  · exact .inr hv
  left
  unfold Vanish at hv
  push Not at hv
  obtain ⟨c, t, x, y, hn⟩ := hv
  let p : Probe d n 2 :=
    ⟨k, c, fun j => if j = 0 then t else x, fun j => if j = 0 then t else y⟩
  refine symBorder_of_minor hd hT hs i p hi ?_
  rw [Matrix.det_fin_two, sub_ne_zero]
  change weighted T i k c t t * weighted T i k c x y ≠
    weighted T i k c t y * weighted T i k c x t
  rw [mul_comm (weighted T i k c t y)]
  exact hn

theorem pure_relation {T : Tensor d n} {i k : Fin d} (h : Vanish T i k)
    (w : Word d n) (t x y : Fin n) :
    entry T i k w t t * entry T i k w x y = entry T i k w x t * entry T i k w t y := by
  simpa only [weighted_unit] using h (unitWord w) t x y

theorem cross_relation {T : Tensor d n} {i k : Fin d} (h : Vanish T i k)
    (u v : Word d n) (t x y : Fin n) :
    entry T i k u t t * entry T i k v x y + entry T i k v t t * entry T i k u x y =
      entry T i k u x t * entry T i k v t y + entry T i k v x t * entry T i k u t y := by
  have e := h (unitWord u + unitWord v) t x y
  simp only [weighted_add, weighted_unit] at e
  linear_combination e - pure_relation h u t x y - pure_relation h v t x y

private theorem diagonal_calc (a b c d e f : ℂ)
    (h : a * c = b * b) (j : d * f = e * e)
    (k : a * f + d * c = b * e + e * b) : a * e = d * b := by
  have hsq : (a * e - d * b)^2 = 0 := by
    linear_combination a * d * k - a^2 * j - d^2 * h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

theorem row_relation {T : Tensor d n} (hs : Symmetric T) {i k : Fin d} (hi : k ≠ i)
    (h : Vanish T i k) (u v : Word d n) (t x : Fin n) :
    entry T i k u t t * entry T i k v x t = entry T i k v t t * entry T i k u x t := by
  have a := pure_relation h u t x x
  have b := pure_relation h v t x x
  have c := cross_relation h u v t x x
  rw [entry_symm hs i k hi u t x] at a c
  rw [entry_symm hs i k hi v t x] at b c
  exact diagonal_calc _ _ _ _ _ _ a b c

private theorem fiber_calc (a b c d e f g l : ℂ) (ha : a ≠ 0)
    (h : a * c = b * l) (j : a * e = d * b)
    (k : a * f + d * c = b * g + e * l) : a * f = b * g := by
  apply mul_left_cancel₀ ha
  linear_combination a * k - d * h + l * j

theorem fiber_relation {T : Tensor d n} (hs : Symmetric T) {i k : Fin d} (hi : k ≠ i)
    (h : Vanish T i k) (u : Word d n) (t : Fin n) (ht : entry T i k u t t ≠ 0)
    (v : Word d n) (x y : Fin n) :
    entry T i k u t t * entry T i k v x y = entry T i k u x t * entry T i k v t y :=
  fiber_calc _ _ _ _ _ _ _ _ ht (pure_relation h u t x y)
    (row_relation hs hi h u v t x) (cross_relation h u v t x y)

end TensorFrontiers.TR10.Binding
