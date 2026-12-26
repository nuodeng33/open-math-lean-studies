module

public import RankCompetition.NR01.TransferThirtyCycle

/-! Every neighbor at a separated block is accounted for.
Two are the adjacent positions of the circle, two are the
other positions in the block, and the last lies between
the latter two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {a b z : Site} {P : Block F}

lemma Side.five (A : Side) (i : Site) :
    (univ.filter fun j => A.Adj i j).card ≤ 5 := by
  obtain ⟨u,_,h⟩ := A.neighbor_data i
  have hs : (univ.filter fun j => A.Adj i j) ⊆ (A.mask i)ᶜ.image u := by
    intro j hj
    obtain ⟨k,hk⟩ := (mem_filter.mp hj).2
    exact mem_image.mpr ⟨k,mem_compl.mpr hk.1,(h k hk.1).1.unique hk⟩
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_compl,A.size,Fintype.card_fin]))

lemma System.succ (F : System) : F.X.Adj 0 1 := by
  obtain ⟨Q⟩ := F.block
  obtain ⟨w,hw⟩ := Q.advance
  obtain ⟨k,_,_,_,_,hk⟩ := Q.gate hw
  exact ⟨k,hk⟩

lemma System.pred (F : System) : F.X.Adj 0 29 := F.reflect.succ

namespace Block.Separated

variable (h : P.Separated a b)

include h

lemma opposite_neighbor : ∃ j, F.X.Adj 0 j ∧ a.val < j.val ∧ j.val < b.val := by
  let Q := P.move h.first
  obtain ⟨w,hw⟩ := Q.advance
  obtain ⟨k,hx,hy,hy',_,_⟩ := Q.gate hw
  have hi := h.cycle.second
  obtain ⟨u,hu⟩ := (F.slide a).X.next (Q.missing (Q.not_next h.cycle.apart) hx hy hi)
  have hh := Q.aligned_move hw hy hy' hi hu
  have hn : (0-a).val ≠ u.val := fun he => hu.ne (Fin.ext he)
  rw [h.cycle.last_val hw,h.moved_left,h.moved_right] at hh
  rw [h.moved_right] at hn
  obtain ⟨hl,hr⟩ := inside h.listed u.isLt hn hh
  refine ⟨u+a,⟨k,?_⟩,?_,?_⟩
  · change F.X.Step (0-a+a) (u+a) k at hu
    rw [sub_add_cancel] at hu
    exact hu
  · rw [Fin.val_add];omega
  rw [Fin.val_add];omega

lemma neighbors (hz : F.X.Adj 0 z) (hlo : 2 ≤ z.val) (hhi : z.val ≤ 28) :
    a.val ≤ z.val ∧ z.val ≤ b.val := by
  obtain ⟨j,hj,hl,hr⟩ := h.opposite_neighbor
  have ha := h.lo
  have hb := h.hi
  have hu : F.X.Adj 0 a := ⟨_,P.step P.zero h.first (by rw [Ne,Fin.ext_iff];omega)⟩
  have hv : F.X.Adj 0 b := ⟨_,P.step P.zero h.second (by rw [Ne,Fin.ext_iff];omega)⟩
  let S := univ.filter fun i => F.X.Adj 0 i
  have hm {i} (h : F.X.Adj 0 i) : i ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  have hs : ({1,a,j,b,29}:Finset Site) ⊆ S :=
    insert_subset (hm F.succ) (insert_subset (hm hu) (insert_subset (hm hj)
      (insert_subset (hm hv) (singleton_subset_iff.mpr (hm F.pred)))))
  have hc : ({1,a,j,b,29}:Finset Site).card = 5 := by
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
      card_singleton]
    all_goals simp only [mem_insert,mem_singleton,Fin.ext_iff];omega
  have he := eq_of_subset_of_card_le hs (hc.symm ▸ F.X.five 0)
  have hh := hm hz
  rw [← he] at hh
  simp only [mem_insert,mem_singleton,Fin.ext_iff] at hh
  omega

end Block.Separated

end RankCompetition.NR01.Odd.Thirty
