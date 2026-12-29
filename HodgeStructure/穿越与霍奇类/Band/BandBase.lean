import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Basic

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def dot (x y : ι → ℝ) := ∑ i, x i * y i

def avg (w : ι → ℝ) (v : ι → κ → ℝ) : κ → ℝ := fun a => ∑ i, w i * v i a

theorem commute (x y : ι → ℝ) : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem distance (x y : ι → ℝ) : 2 * dot x y ≤ dot x x + dot y y := by
  unfold dot
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

theorem distribute (w : ι → ℝ) (v : ι → κ → ℝ) (x : κ → ℝ) :
    dot (avg w v) x = ∑ i, w i * dot (v i) x := by
  unfold dot avg
  simp_rw [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem right_distribute (w : ι → ℝ) (v : ι → κ → ℝ) (x : κ → ℝ) :
    dot x (avg w v) = ∑ i, w i * dot x (v i) := by
  rw [commute, distribute]
  exact sum_congr rfl fun i _ => by rw [commute]

omit [Fintype ι] in
theorem weighted_lt {s : Finset ι} {w f : ι → ℝ} {c : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : 0 < ∑ i ∈ s, w i)
    (hf : ∀ i ∈ s, 0 < w i → c < f i) :
    (∑ i ∈ s, w i) * c < ∑ i ∈ s, w i * f i := by
  rw [sum_mul]
  obtain ⟨i,hi,hp⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  apply sum_lt_sum
  · intro j hj
    rcases (hw j hj).eq_or_lt with e|g
    · simp [←e]
    · exact (mul_lt_mul_of_pos_left (hf _ hj g) g).le
  · have hp' := (hw i hi).lt_of_ne hp.symm
    exact ⟨i,hi,mul_lt_mul_of_pos_left (hf _ hi hp') hp'⟩

structure Balanced (w : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  cap : ∀ i, 2 * w i ≤ 1

theorem strictMean {w : ι → ℝ} {v : ι → κ → ℝ} {c : ℝ} (hw : Balanced w)
    (hp : ∀ i j, 0 < w i → 0 < w j → i ≠ j → c < dot (v i) (v j)) :
    c < dot (avg w v) (avg w v) := by
  classical
  by_contra! h
  have bad : ∃ i, 0 < w i ∧ dot (v i) (avg w v) ≤ c := by
    by_contra! hn
    have e := weighted_lt (s := univ) (c := c) (w := w)
      (f := fun i => dot (v i) (avg w v)) (fun i _ => hw.nn i)
      (by rw [hw.total]; exact zero_lt_one) (fun i _ => hn i)
    rw [hw.total, one_mul, ← distribute] at e
    exact h.not_gt e
  obtain ⟨i,hi,hm⟩ := bad
  let s : Finset ι := univ.erase i
  have ew : ∑ j ∈ s, w j = 1 - w i := by
    rw [eq_sub_iff_add_eq, ← hw.total]
    exact sum_erase_add _ _ (mem_univ i)
  have ep := weighted_lt (s := s) (c := c) (w := w)
    (f := fun j => dot (v i) (v j)) (fun j _ => hw.nn j)
    (by rw [ew]; linarith [hw.cap i])
    (fun j hj hjp => hp i j hi hjp (ne_of_mem_erase hj).symm)
  rw [ew] at ep
  have gt : w i * dot (v i) (v i) + (1-w i)*c < dot (v i) (avg w v) := by
    rw [right_distribute, ← sum_erase_add _ _ (mem_univ i), add_comm]
    exact add_lt_add_left ep _
  have lt : dot (v i) (v i) < c := by
    by_contra! h'
    nlinarith [mul_nonneg hi.le (sub_nonneg.mpr h')]
  nlinarith [distance (v i) (avg w v), mul_nonneg
    (sub_nonneg.mpr (hw.cap i)) (sub_nonneg.mpr lt.le)]

end Band
