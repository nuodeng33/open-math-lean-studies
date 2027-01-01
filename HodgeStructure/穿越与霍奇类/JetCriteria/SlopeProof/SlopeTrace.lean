import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace SlopeTrace
open Finset
variable {R I J : Type*} [CommRing R] [Fintype I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem killed (u : I → J → R) (c : J → R)
    (h : ∀ j, ∑ i, u i j = 0) :
    (∑ i, ∑ j, u i j*c j) = 0 := by
  rw [sum_comm]
  simp only [←sum_mul, h, zero_mul, sum_const_zero]

theorem isolate (u : I → J → R) (c : J → R)
    (j₀ : J) (w : I → R) (scale : R)
    (h : ∀ j, ∑ i, w i*u i j = if j = j₀ then scale else 0) :
    (∑ i, w i * ∑ j, u i j*c j) = scale*c j₀ := by
  simp only [mul_sum, ←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul, h, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

theorem factor (u : I → J → R) (c : J → R)
    (j₀ : J) (w r t : I → R) (scale d : R)
    (balanced : ∀ j, ∑ i, u i j = 0)
    (h : ∀ j, ∑ i, w i*u i j = if j = j₀ then scale else 0)
    (hw : ∀ i, w i = 1+d*r i)
    (ht : ∀ i, t i = ∑ j, u i j*c j) :
    scale*c j₀ = d*∑ i, r i*t i := by
  have hz : ∑ i, t i = 0 := by
    simp only [ht]
    exact killed u c balanced
  calc
    _ = ∑ i, w i*t i := by simp only [ht]; exact (isolate u c j₀ w scale h).symm
    _ = ∑ i, (t i+d*(r i*t i)) := by
        apply sum_congr rfl
        intro i _
        rw [hw]
        ring
    _ = _ := by rw [sum_add_distrib,hz,zero_add,mul_sum]

end SlopeTrace
