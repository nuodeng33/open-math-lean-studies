module

public import KhanSieve.Four

/-! Updating the four tracked pivots and counting all missing rows below the new one. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

def addRow (q : Four) (z : ℕ) : Four :=
  if q.x < z then ⟨z,q.x,q.y,q.u⟩ else ⟨q.x,z,q.y,q.u⟩

def gapFee (k : ℕ) (q : Four) (z : ℕ) :=
  3*k+1+(if q.x < z then 1 else 0)-z

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}
variable {q : Four}

lemma Shape.insert (h : Shape D q) (hz : z ∉ D) (hi : q.y < z) :
    Shape (Insert.insert z D) (addRow q z) := by
  have ho := h.order
  have hp := h.pos
  have ne : z ≠ q.x := fun e => hz (e ▸ h.x)
  by_cases hx : q.x < z
  · have hr : rank D z = 0 := by have := rank_le (D := D) hx.le;have := h.rx;omega
    rw [addRow,ite_eq_left hx]
    refine ⟨Finset.mem_insert_self ..,Finset.mem_insert_of_mem h.x,
      Finset.mem_insert_of_mem h.y,Finset.mem_insert_of_mem h.u,?_,?_,?_,?_,by dsimp;omega⟩
    all_goals simp only [rank_insert hz,h.rx,h.ry,h.ru,hr]; split <;> omega
  have hr : rank D z = 1 := by
    have := rank_lt (show z < q.x by omega) h.x
    have := rank_le (D := D) hi.le
    have := h.ry
    omega
  rw [addRow,ite_eq_right hx]
  refine ⟨Finset.mem_insert_of_mem h.x,Finset.mem_insert_self ..,
    Finset.mem_insert_of_mem h.y,Finset.mem_insert_of_mem h.u,?_,?_,?_,?_,by dsimp;omega⟩
  all_goals simp only [rank_insert hz,h.rx,h.ry,h.ru,hr]; split <;> omega

lemma gap_count (D : Finset ℕ) (a b z : ℕ) (hz : z ∉ D) :
    (gaps D a b z).card + D.card ≤ z + rank D z := by
  have sub : gaps D a b z ∪ D ⊆ Finset.range z ∪ highRows D z := by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · have ht := Finset.mem_range.mp (Finset.mem_sdiff.mp h).1
      unfold cutoff at ht
      exact Finset.mem_union_left _ (Finset.mem_range.mpr (by split at ht <;> omega))
    rcases lt_or_gt_of_ne (show i ≠ z from fun e => hz (e ▸ h)) with ht|ht
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr ht)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,ht⟩)
  have hd : Disjoint (gaps D a b z) D :=
    Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  rw [← Finset.card_union_of_disjoint hd]
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le ..).trans_eq (by rw [Finset.card_range];rfl))

theorem gap_le (tr : Track D k e) (h : Shape D q) (ok : Choice D a b z)
    (hi : q.y < z) : gapFee k q z ≤ fee D k a b z := by
  have hh := gap_count D a b z ok.fresh
  have := rank_le (D := D) hi.le
  have := h.ry
  have := tr.card
  unfold gapFee fee
  split
  next hz => have := rank_le (D := D) hz.le;have := h.rx;omega
  omega

end
end MultiplicationBudget.KhanSieve
