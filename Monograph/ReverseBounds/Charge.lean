module

public import ReverseBounds.Ledger

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section


variable {D : Finset ℕ} {a z d : ℕ} {w : ℕ → ℝ}

structure Affordable (D : Finset ℕ) (a z : ℕ) (w : ℕ → ℝ) : Prop where
  start : w 0 ≤ 0
  high : ∀ j ∈ D, w j ≤ 1
  low : ∀ j ∈ D, j ≤ a → w j ≤ 1/2
  early : ∀ j ∈ D, a+j ≤ z → w j ≤ 0
  pair : ∀ j ∈ D, 0 < j → j ≤ a → z < a+j → a+j ∈ D → w j + w (a+j) ≤ 1

theorem Affordable.credit (h : Affordable D a z w) :
    ∑ j ∈ freeRows D a z, w j ≤ ∑ j ∈ highRows D a, (1 - w j) := by
  let r := fun j => if j ∈ highRows D a then 1-w j else 0
  have hr (j : ℕ) : 0 ≤ r j := by
    unfold r
    split
    next hj => exact sub_nonneg.mpr (h.high _ (Finset.mem_filter.mp hj).1)
    exact le_rfl
  let F := freeRows D a z
  let I := F.image (fun j => a+j)
  have inj : Set.InjOn (fun j => a+j) (↑F : Set ℕ) :=
    fun _ _ _ _ e => Nat.add_left_cancel e
  calc
    _ ≤ ∑ j ∈ F, r (a+j) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      obtain ⟨hj,hs⟩ := Finset.mem_filter.mp hj
      obtain ⟨mem,le⟩ := Finset.mem_filter.mp hj
      rcases Nat.eq_zero_or_pos j with rfl|pos
      · exact h.start.trans (hr _)
      rcases le_or_gt (a+j) z with he|ht
      · exact (h.early _ mem he).trans (hr _)
      have hm := hs.resolve_left ht.not_ge
      have hi : a+j ∈ highRows D a := Finset.mem_filter.mpr ⟨hm,by omega⟩
      rw [show r (a+j) = 1-w (a+j) from ite_eq_left hi]
      exact le_sub_iff_add_le.mpr (h.pair _ mem pos le ht hm)
    _ = ∑ j ∈ I, r j := (Finset.sum_image inj).symm
    _ = ∑ j ∈ I ∩ highRows D a, (1-w j) := Finset.sum_ite_mem ..
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ hj _ => sub_nonneg.mpr (h.high _ (Finset.mem_filter.mp hj).1))

theorem Affordable.bound (h : Affordable D a z w) :
    2*∑ j ∈ D, w j ≤ cost D a z := by
  have top : ∑ j ∈ firstRows D a, w j + ∑ j ∈ highRows D a, w j = ∑ j ∈ D, w j := by
    simpa only [firstRows,highRows,not_le] using
      Finset.sum_filter_add_sum_filter_not D (fun j => j ≤ a) w
  have sub : ∑ j ∈ freeRows D a z, w j + ∑ j ∈ charged D a z, w j =
      ∑ j ∈ firstRows D a, w j := by
    simpa only [freeRows,charged,not_or,not_le] using
      Finset.sum_filter_add_sum_filter_not (firstRows D a) (fun j => a+j ≤ z ∨ a+j ∈ D) w
  have small : ∑ j ∈ charged D a z, w j ≤ ∑ _j ∈ charged D a z, (1/2:ℝ) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    obtain ⟨hd,le⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hj).1
    exact h.low _ hd le
  have large := h.credit
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at large
  rw [Finset.sum_const,nsmul_eq_mul] at small
  rw [cost]
  push_cast
  linarith only [top,sub,small,large]

theorem cheap_bound (D : Finset ℕ) {a z d : ℕ} (hd : 0 < d) (hz : z < a+d) :
    D.card ≤ cost D a z + d := by
  let w := fun j => if d ≤ j then (1/2:ℝ) else 0
  have he : Affordable D a z w := by
    constructor
    · simp [w,hd.ne']
    · intro j _; unfold w; split <;> norm_num
    · intro j _ _; unfold w; split <;> norm_num
    · intro j _ hs
      rw [show w j = 0 from ite_eq_right (by omega)]
    intro j _ _ _ _ _
    unfold w
    split <;> split <;> norm_num
  have pay := he.bound
  rw [Finset.mul_sum,show (fun j => 2*w j) = fun j => if d ≤ j then (1:ℝ) else 0 by
    funext j; unfold w; split <;> norm_num] at pay
  rw [Finset.sum_boole] at pay
  have hc : (D.filter (fun j => d ≤ j)).card ≤ cost D a z := by exact_mod_cast pay
  have hl : (D.filter (fun j => ¬d ≤ j)).card ≤ d := by
    apply le_trans _ (Finset.card_range d).le
    exact Finset.card_le_card (fun j hj => Finset.mem_range.mpr (by
      have := (Finset.mem_filter.mp hj).2
      omega))
  have h := Finset.card_filter_add_card_filter_not (s := D) (fun j => d ≤ j)
  omega

end
end MultiplicationBudget.ReverseBounds
