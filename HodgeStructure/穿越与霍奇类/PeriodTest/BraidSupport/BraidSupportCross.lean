import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Two consecutive commuting reflections. Each acquires the same increment. -/
namespace BraidSupport

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def conj (A : Module.End ℚ V) (u v : V) : V := u - A u + v

theorem cross_left (S A : Module.End ℚ V) (c e : V)
    (hS : S * S = 1) (hcomm : S * A = A * S) (hc : S c = -c) :
    conj S (c + S e) (S (A c)) = c + ((c - A c) - (e - S e)) := by
  have h1 : S (S e) = e := by rw [← mul_apply_eq_comp, hS]; rfl
  have h2 : S (A c) = -A c := by
    rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp, hc, map_neg]
  rw [conj, map_add, h1, h2, hc]
  module

theorem cross_right (S A : Module.End ℚ V) (c e : V)
    (hcomm : S * A = A * S) (he : A e = -e) :
    conj A (c + S e) (S (A e)) = e + ((c - A c) - (e - S e)) := by
  have h2 : A (S e) = -S e := by
    rw [← mul_apply_eq_comp, ← hcomm, mul_apply_eq_comp, he, map_neg]
  rw [conj, map_add, h2, he, map_neg]
  module

theorem return_inner (T : Module.End ℚ V) (u w c : V) :
    conj T (u+w) c = conj T u c + (w-T w) := by
  simp only [conj, map_add]
  module

theorem outer_eq (S A : Module.End ℚ V) (c e : V)
    (hS : S * S = 1) (hcomm : S * A = A * S) (hc : S c = -c) (he : A e = -e) :
    conj S (c + S e) (S (A c)) - c = conj A (c + S e) (S (A e)) - e := by
  rw [cross_left S A c e hS hcomm hc, cross_right S A c e hcomm he,
    add_sub_cancel_left, add_sub_cancel_left]

end BraidSupport
