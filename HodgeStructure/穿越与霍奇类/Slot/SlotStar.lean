import SlotSigns
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Finset
namespace SlotCharge

theorem star {X : Type} [Fintype X] (w : X → ℝ) (C x y : ℝ) (u v : X → ℝ)
    (hw : ∀ i, 0 < w i) (hc : (∑ i, w i) < C)
    (he : x ≤ y) (hu : ∀ i, u i ≤ y) (hv : ∀ i, x ≤ v i)
    (hne : ¬ (x = y ∧ ∀ i, u i = y ∧ x = v i)) :
    C*(x-y) + ∑ i, w i * (u i - v i) < 0 := by
  rcases he.eq_or_lt with rfl|hlt
  · obtain ⟨i,hi⟩ : ∃ i, ¬ (u i = x ∧ x = v i) := by
      by_contra! h
      exact hne ⟨rfl,h⟩
    have h : u i < v i := by
      rcases (hu i).eq_or_lt with e | l
      · exact e.trans_lt ((hv i).lt_of_ne (fun f => hi ⟨e,f⟩))
      · exact l.trans_le (hv i)
    rw [sub_self,mul_zero,zero_add]
    exact sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j).le
        (sub_nonpos.mpr ((hu j).trans (hv j))))
      ⟨i,mem_univ _,mul_neg_of_pos_of_neg (hw i) (sub_neg.mpr h)⟩
  · have hg : (∑ i, w i * (u i - v i)) ≤ (∑ i, w i)*(y-x) := by
      rw [Finset.sum_mul]
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (sub_le_sub (hu i) (hv i)) (hw i).le)
    linarith [mul_lt_mul_of_pos_right hc (sub_pos.mpr hlt)]

abbrev BitPair := Fin 4
abbrev Label := BitPair × BitPair

def char (i j : BitPair) : ℤ := if i = 0 ∨ j = 0 ∨ i = j then 1 else -1
def q0 (i : BitPair) : ℤ := if i = 0 then 1 else -1
def Q (i : Label) : ℤ := q0 i.1 * q0 i.2
def Xc (i j : Label) : ℤ := char i.1 j.1 * char i.2 j.2

theorem sumFour : ∀ b, ∑ i, q0 i * char b i = -2 * q0 b := by decide
theorem gramFour : ∀ a b, ∑ i, char i a * char i b = if a = b then (4:ℤ) else 0 := by decide

theorem walsh (b : Label) : ∑ i, Q i * Xc b i = 4 * Q b := by
  unfold Q Xc
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ i, q0 i * char b.1 i) * ∑ j, q0 j * char b.2 j := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by rw [sumFour,sumFour]; ring

theorem joint (a b : Label) : 2 * (∑ i, Xc i a * Xc i b) =
    if a = b then (32:ℤ) else 0 := by
  have e : (∑ i, Xc i a * Xc i b) =
        (∑ i, char i a.1 * char i b.1) * ∑ j, char j a.2 * char j b.2 := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    unfold Xc
    ring
  rw [e,gramFour,gramFour]
  by_cases h : a.1 = b.1 <;> by_cases g : a.2 = b.2 <;> simp [Prod.ext_iff,h,g]

end SlotCharge
