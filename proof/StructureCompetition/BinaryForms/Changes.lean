module

public import StructureCompetition.BinaryForms.Definiteness

/-! Changes along the interior gaps of an ordered projective chart. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {S : Finset ℝ} {x : ℝ} {u : ℝ × ℝ}

theorem gap_last (h : S.Nonempty) (hl : ∀ t∈S, t<x) :
    gaps (insert x S)=insert (S.max' h,x) (gaps S) := by
  have hv := S.max'_mem h
  have hx := hl _ hv
  ext u
  rw [Finset.mem_insert,gap_mem,gap_mem]
  constructor
  · intro g
    have hu : u.1∈S := by
      rcases Finset.mem_insert.mp g.left with he|he
      · rcases Finset.mem_insert.mp g.right with he'|he'
        · exact (g.lt.ne (he.trans he'.symm)).elim
        exact ((g.lt.trans (hl _ he')).ne he).elim
      exact he
    rcases Finset.mem_insert.mp g.right with he|he
    · left
      refine Prod.ext (le_antisymm (S.le_max' _ hu) ?_) he
      by_contra! ht
      exact hx.not_ge (he.symm.trans_le (g.next _ (Finset.mem_insert_of_mem hv) ht))
    exact .inr ⟨hu,he,g.lt,fun y hy => g.next y (Finset.mem_insert_of_mem hy)⟩
  rintro (rfl|g)
  · refine ⟨Finset.mem_insert_of_mem hv,Finset.mem_insert_self _ _,hx,fun y hy he => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact le_rfl
    exact (he.not_ge (S.le_max' _ hy)).elim
  refine ⟨Finset.mem_insert_of_mem g.left,Finset.mem_insert_of_mem g.right,g.lt,
    fun y hy he => ?_⟩
  rcases Finset.mem_insert.mp hy with rfl|hy
  · exact (hl _ g.right).le
  exact g.next _ hy he

def changes (S : Finset ℝ) (a : ℝ → ℝ) :=
  (gaps S).filter (fun u => a u.1 * a u.2 < 0)

theorem change_mem {a : ℝ → ℝ} :
    u∈changes S a ↔ Gap S u ∧ a u.1*a u.2<0 := by rw [changes,Finset.mem_filter,gap_mem]

theorem change_card (S : Finset ℝ) (a : ℝ → ℝ) : (changes S a).card≤S.card-1 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (gap_card S)

theorem change_last (h : S.Nonempty) (hl : ∀ t∈S, t<x) (a : ℝ → ℝ) :
    (changes (insert x S) a).card =
      (changes S a).card + if a (S.max' h)*a x<0 then 1 else 0 := by
  have hn : (S.max' h,x)∉changes S a := fun g =>
    (hl x (change_mem.mp g).1.right).false
  rw [changes,gap_last h hl,Finset.filter_insert]
  change (if a (S.max' h)*a x<0 then insert (S.max' h,x) (changes S a)
    else changes S a).card=_
  split
  · rw [Finset.card_insert_of_notMem hn]
  exact (Nat.add_zero _).symm

end
end StructureCompetition.BinaryForms
