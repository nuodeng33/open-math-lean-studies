module

public import RankCompetition.NR01.TransferThirtySegment

/-! If no two positions are adjacent, their two incident rows
are all distinct. This exhausts the counting bound and fixes
the position of the last row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {i j z : Site}

namespace Block

variable (P : Block F)

lemma not_next (hp : ¬P.Touch) : 1 ∉ P.C :=
  fun h => hp ⟨0,P.zero,by rw [zero_add];exact h⟩

lemma sparse_count (hp : ¬P.Touch) :
    P.C.card = 3 ∧ P.D = (P.C.image fun t => 0-t) ∪ (P.C.image fun t => 1-t) := by
  let S := P.C.image fun t => 0-t
  let T := P.C.image fun t => 1-t
  have hd : Disjoint S T := by
    refine disjoint_left.mpr fun r hr hr' => ?_
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    obtain ⟨b,hb,he⟩ := mem_image.mp hr'
    have h : b = a+1 := by
      calc
        b = 1-(1-b) := (sub_sub_cancel _ _).symm
        _ = _ := by rw [he];abel
    exact hp ⟨a,ha,h ▸ hb⟩
  have hs : S ∪ T ⊆ P.D := by
    intro r hr
    rcases mem_union.mp hr with h|h <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    · exact P.sparse ha (Or.inl (by abel))
    exact P.sparse ha (Or.inr (by abel))
  have hc (r : Site) : (P.C.image fun t => r-t).card = P.C.card :=
    card_image_of_injective _ fun a b h => by simpa using congrArg (fun k => r-k) h
  have hh : (S ∪ T).card = P.C.card+P.C.card := by
    rw [card_union_of_disjoint hd,hc 0,hc 1]
  have hh' := card_le_card hs
  have hm : 3 ≤ P.C.card := P.many
  have hn := P.small
  exact ⟨by omega,(eq_of_subset_of_card_le hs (by omega)).symm⟩

structure Separated (a b : Site) : Prop where
  apart : ¬P.Touch
  first : a ∈ P.C
  second : b ∈ P.C
  lo : 2 ≤ a.val
  mid : a.val+2 ≤ b.val
  hi : b.val ≤ 28

lemma separate (hp : ¬P.Touch) : ∃ a b, P.Separated a b := by
  have hc : (P.C.erase 0).card = 2 := by rw [card_erase_of_mem P.zero,(P.sparse_count hp).1]
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hc
  have hu : ∃ i j : Site, i ∈ P.C.erase 0 ∧ j ∈ P.C.erase 0 ∧ i.val < j.val := by
    rw [he]
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _),h⟩
    exact ⟨b,a,mem_insert_of_mem (mem_singleton_self _),mem_insert_self _ _,h⟩
  obtain ⟨i,j,hi,hj,hl⟩ := hu
  obtain ⟨hi₀,hi⟩ := mem_erase.mp hi
  obtain ⟨_,hj⟩ := mem_erase.mp hj
  have h₀ : i.val ≠ 0 := fun h => hi₀ (Fin.ext h)
  have h₁ : i.val ≠ 1 := fun h => P.not_next hp ((show i = 1 from Fin.ext h) ▸ hi)
  have h₂ : j.val ≠ 29 := by
    intro h
    have he : j = 29 := Fin.ext h
    exact hp ⟨29,he ▸ hj,P.zero⟩
  have h₃ : i.val+1 ≠ j.val := by
    intro h
    have he : i+1 = j := by
      apply Fin.ext
      rw [Fin.val_add,show (1:Site).val = 1 by rfl,h,Nat.mod_eq_of_lt j.isLt]
    exact hp ⟨i,hi,he.symm ▸ hj⟩
  exact ⟨i,j,hp,hi,hj,by omega,by omega,by omega⟩

end Block

end RankCompetition.NR01.Odd.Thirty
