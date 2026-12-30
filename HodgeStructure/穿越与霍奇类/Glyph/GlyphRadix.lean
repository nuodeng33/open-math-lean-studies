import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

/-- Integral row, multiplicity vector and their pairing. -/
def dot (a t : I → ℤ) := ∑ i, a i * t i
def size (t : I → ℤ) := ∑ i, |t i|
def weight (H : ℤ) : List (I → ℤ) → I → ℤ
  | [] => fun _ => 1
  | a :: M => fun i => H * weight H M i + 2 * a i

def balanced (M : List (I → ℤ)) (t : I → ℤ) :=
  (∑ i, t i) = 0 ∧ ∀ a ∈ M, dot a t = 0

def digits (M : List (I → ℤ)) (B : ℤ) :=
  ∀ a ∈ M, ∀ i, 0 ≤ a i ∧ a i ≤ B

theorem size_nonneg (t : I → ℤ) : 0 ≤ size t :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem pair_cons (H : ℤ) (a t : I → ℤ) (M : List (I → ℤ)) :
    dot (weight H (a :: M)) t = H * dot (weight H M) t + 2 * dot a t := by
  simp only [dot, weight, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem pair_empty (H : ℤ) (t : I → ℤ) :
    dot (weight H []) t = ∑ i, t i := by simp [dot,weight]

theorem smallDigit {a t : I → ℤ} {B : ℤ}
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ B) :
    |dot a t| ≤ B * size t := by
  unfold dot size
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (h i).1]
  exact mul_le_mul_of_nonneg_right (h i).2 (abs_nonneg _)

theorem noCancellations {x y H : ℤ} (hp : 0 < H) (hb : 2 * |y| < H)
    (he : H * x + 2 * y = 0) : x = 0 ∧ y = 0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · have h' : x ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left h' hp.le,le_abs_self y]
  · rw [h,mul_zero,zero_add] at he
    exact ⟨h,by omega⟩
  · have h' : 1 ≤ x := h
    nlinarith [mul_le_mul_of_nonneg_left h' hp.le,neg_le_abs y]

end
end FiniteHodge
