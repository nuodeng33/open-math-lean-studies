module

public import RankCompetition.NR01.ShadowBox

/-!
# Two far directions cannot use the same free direction
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}


variable {k l m : I} {n : ℕ} (M : Picture n W b) (C : Wheel W b)

include M C in
theorem box_packet (hs : Short W b) (h : F.Box x i j k l m) (hb : F.FarTip x k l m) :
    ∃ P : Packet W b, P.Filled ∧ F.add x i ∈ P.T ∧ P.T.erase (F.add x i) ⊆ {k,l} ∧
      k ∈ P.T ∧ l ∈ P.T ∧ F.add x j ∉ P.U := by
  have ha := h.far
  have hx := h.grid.free
  obtain ⟨P,hL,hU,_⟩ := F.rooted M C (F.far_fork hs ha)
  change P.L = {F.turn x i j,j,m} at hL
  change P.U = insert (F.turn x i j) (active (F.next x i).val) at hU
  rw [ha.via] at hL hU
  have hk := h.grid.b.left
  have hl := h.grid.b.right
  have hkm := F.keeps hk ha.other h.m_k
  have hkj := F.keeps hk ha.right h.grid.jk
  have hkl := F.keeps hk hl h.grid.b.diff.symm
  have hmi : F.add x i ≠ F.add x m := fun e => ha.ki (hx ha.other ha.left e.symm)
  have hmj : F.add x j ≠ F.add x m := fun e => ha.kj (hx ha.other ha.right e.symm)
  refine ⟨P,⟨F.next (F.next x k) l,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [hL,← hb.via]
    exact insert_subset ((F.star _).adds _ hkl)
      (insert_subset (F.keeps hkl hkj h.grid.jl) (singleton_subset_iff.mpr
        (F.keeps hkl hkm h.ml)))
  · rw [Packet.T,hU,hL]
    exact mem_sdiff.mpr ⟨mem_insert_of_mem ((F.star _).adds _ ha.left),by
      simp [hmi,F.add_fresh ha.left ha.right,F.add_fresh ha.left ha.other]⟩
  · intro a hh
    rw [Packet.T,hU,hL,F.exchange ha.left,F.box_list h] at hh
    simp only [mem_erase,mem_sdiff,mem_insert,mem_singleton] at hh ⊢
    tauto
  · rw [Packet.T,hU,hL]
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (F.keeps ha.left hk h.grid.ik.symm),by
      simp [(F.add_fresh ha.other hk).symm,h.grid.jk.symm,h.m_k.symm]⟩
  · rw [Packet.T,hU,hL]
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (F.keeps ha.left hl h.grid.il.symm),by
      simp [(F.add_fresh ha.other hl).symm,h.grid.jl.symm,h.ml.symm]⟩
  rw [hU]
  intro ht
  exact F.off_next ha.left (F.enters ha.right)
    (fun e => ha.diff (hx ha.left ha.right e.symm)) ((mem_insert.mp ht).resolve_left hmj)

include M C in
theorem no_both (hs : Short W b) (h : F.Box x i j k l m) (hb : F.FarTip x k l m) : False := by
  obtain ⟨P,hp,hpi,hp',_,_,_⟩ := F.box_packet M C hs h hb
  obtain ⟨Q,hq,_,_,hqk,hql,hqi⟩ := F.box_packet M C hs (F.box_left hs h) hb
  apply P.excludes_triple M F C hp hpi hq
  rintro z ⟨r,hr,rfl⟩
  refine ⟨hp'.trans ((insert_subset hqk (singleton_subset_iff.mpr hql)).trans (Q.common hr)),?_⟩
  intro hv
  have hm := (P.member_iff F).mp hv hpi
  rw [Q.act _ hr] at hm
  exact hqi (mem_erase.mp hm).2

include M C in
theorem box_other (hs : Short W b) (h : F.Box x i j k l m) :
    F.FarTip x k l i ∨ F.FarTip x k l j := by
  obtain ⟨r,hr⟩ := F.far_exists hs h.grid.free h.grid.b
  have he := hr.other
  rw [F.box_list h] at he
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl hr
  · exact Or.inr hr
  · exact (hr.ki rfl).elim
  · exact (hr.kj rfl).elim
  exact (F.no_both M C hs h hr).elim


end FiveSlice

end RankCompetition.NR01.Odd.Slice
