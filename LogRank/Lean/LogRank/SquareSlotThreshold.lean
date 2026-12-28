module

public import LogRank.SquareSlotFit

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I : Type} [Fintype I] {n : ℕ}

def active (u : I → ℝ) : Finset I := univ.filter fun i => 0 < u i

theorem active_iff (u : I → ℝ) (i : I) : i ∈ active u ↔ 0 < u i := by
  simp [active]

def confined (S : Finset I) (y : Tape I n) := ∀ j, y j ∈ S

def lowerBy (w : ℝ) (x : ℝ) : ℝ := max 0 (x-w)

theorem lower_sum (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (w : ℝ)
    (hw : 0 < w) (hm : ∀ i ∈ active u, w ≤ u i) :
    (∑ i, u i) = (∑ i, lowerBy w (u i)) + w * (active u).card := by
  have he : (∑ i, if i ∈ active u then w else 0) = w * (active u).card := by
    rw [← sum_filter]
    simp [mul_comm]
  rw [← he,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [lowerBy]
  by_cases hi : i ∈ active u
  · rw [ite_eq_left hi,max_eq_right (sub_nonneg.mpr (hm _ hi)),sub_add_cancel]
  · rw [ite_eq_right hi]
    rw [active_iff,not_lt] at hi
    rw [le_antisymm hi (hu _),max_eq_left (by linarith),add_zero]

theorem layer_bound (n : ℕ) (hn : 0 < n) (S : Finset I) (q : Tape I n → ℝ)
    (hq : ∀ y, 0 ≤ q y) (c : ℝ)
    (h : ∀ L ⊆ S, ∑ y, (if confined L y then q y else 0) ≤ c * L.card)
    (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hs : active u ⊆ S) (t : Tape I n → ℝ)
    (ht : ∀ y j, t y ≤ u (y j)) (m : ℕ) (hm : (active u).card ≤ m) :
    ∑ y, t y * q y ≤ c * ∑ i, u i := by
  induction m generalizing t u with
  | zero =>
    have hz : ∀ i, u i = 0 := by
      intro i
      apply le_antisymm _ (hu i)
      by_contra! hi
      exact (not_lt_of_ge hm) (Finset.card_pos.mpr ⟨i,(active_iff _ _).mpr hi⟩)
    rw [show ∑ i, u i = 0 by simp [hz],mul_zero]
    exact sum_nonpos fun y _ => mul_nonpos_of_nonpos_of_nonneg
      ((ht y ⟨0,hn⟩).trans_eq (hz _)) (hq y)
  | succ m ih =>
    by_cases hl : (active u).card ≤ m
    · exact ih u hu hs t ht hl
    obtain ⟨i,hi,hmin⟩ := exists_min_image (active u) u
      (card_pos.mp (by omega))
    let w := u i
    let v := fun j => lowerBy w (u j)
    let r := fun y => lowerBy w (t y)
    have hw : 0 < w := (active_iff _ _).mp hi
    have hv (j) : 0 ≤ v j := le_max_left _ _
    have sub : active v ⊆ active u := by
      intro j hj
      rw [active_iff] at hj ⊢
      change 0 < max 0 (u j-w) at hj
      exact hw.trans (sub_pos.mp ((lt_max_iff.mp hj).resolve_left (lt_irrefl _)))
    have hm' : (active v).card ≤ m := by
      have hp : i ∉ active v := by simp [active_iff,v,w,lowerBy]
      have := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨i,hi,hp⟩)
      omega
    have hr (y) (j) : r y ≤ v (y j) :=
      max_le_max le_rfl (sub_le_sub (ht y j) le_rfl)
    have hend := ih v hv (sub.trans hs) r hr hm'
    have hc (y) : t y * q y ≤ r y * q y +
        w * (if confined (active u) y then q y else 0) := by
      by_cases hy : confined (active u) y
      · rw [ite_eq_left hy,← add_mul]
        exact mul_le_mul_of_nonneg_right
          (sub_le_iff_le_add.mp (le_max_right 0 (t y-w))) (hq _)
      rw [ite_eq_right hy,mul_zero,add_zero]
      unfold confined at hy
      push Not at hy
      obtain ⟨j,hj⟩ := hy
      have ht' : t y ≤ 0 := (ht y j).trans (not_lt.mp (mt (active_iff _ _).mpr hj))
      exact mul_le_mul_of_nonneg_right (ht'.trans (le_max_left _ _)) (hq y)
    apply (sum_le_sum fun y _ => hc y).trans
    rw [sum_add_distrib,← mul_sum,lower_sum u hu w hw hmin]
    exact (add_le_add hend (mul_le_mul_of_nonneg_left (h _ hs) hw.le)).trans_eq (by
      unfold v
      ring)

end LogRank.Square
