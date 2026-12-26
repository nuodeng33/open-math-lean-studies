module

public import RankCompetition.NR01.ShadowBoth

/-!
# A cubical three-face in a matched pair of pentagons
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


variable {k l m : I}

theorem box_strip (hs : Short W b) (hi : F.Isolated)
    (h : F.Box x i j k l m) (hy : ({i,j,k,l} : Finset I) ⊆ active y.val) :
    F.add y i = F.add x i ∧ F.add y l = F.add x l ∧ F.turn y i l = F.add x l ∧
      F.add x j ∉ active y.val := by
  let S := ({i,j,k,l} : Finset I)
  have hx : S ⊆ active x.val :=
    insert_subset h.grid.a.left (insert_subset h.grid.a.right
      (insert_subset h.grid.b.left (singleton_subset_iff.mpr h.grid.b.right)))
  have hz : S.card = 4 := by
    unfold S
    rw [card_insert_of_notMem (by simp [h.grid.a.diff,h.grid.ik,h.grid.il]),
      card_insert_of_notMem (by simp [h.grid.jk,h.grid.jl]),
      card_insert_of_notMem (by simp [h.grid.b.diff]),card_singleton]
  have hf := F.box_flat hs hi h
  have hw : S ⊆ active (F.next x m).val := by
    intro r hr
    have hn : m ∉ S := by simp [S,h.far.ki,h.far.kj,h.m_k,h.ml]
    exact F.keeps hf.at_x (hx hr) (fun e => hn (e ▸ hr))
  rcases F.third_vertex hz hx hw hy (F.linked hf.at_x).ne with rfl|rfl
  · exact ⟨rfl,rfl,F.square_else hs hi h.grid.free h.grid.a h.grid.b.right h.grid.il
      h.grid.jl.symm,F.enters h.grid.a.right⟩
  have hn := F.box_next hs hi h
  have ei := hf.stable i h.grid.a.left h.far.ki.symm
  have el := hf.stable l h.grid.b.right h.ml.symm
  have et := F.square_else hs hi hn.grid.free hn.grid.a hn.grid.b.right hn.grid.il
    hn.grid.jl.symm
  exact ⟨ei,el,et.trans el,F.off_next hf.at_x (F.enters h.grid.a.right)
    (fun e => h.far.kj (h.grid.free hf.at_x h.grid.a.right e.symm))⟩

theorem box_slab (hs : Short W b) (hi : F.Isolated)
    (h : F.Box x i j k l m) (hy : ({j,k,l} : Finset I) ⊆ active y.val) :
    F.add y l = F.add x l ∧ F.add x j ∉ active y.val := by
  let T := ({i,j,k,l} : Finset I)
  have hx : T ⊆ active x.val :=
    insert_subset h.grid.a.left (insert_subset h.grid.a.right
      (insert_subset h.grid.b.left (singleton_subset_iff.mpr h.grid.b.right)))
  have hy' : T.erase i ⊆ active y.val := by
    exact fun _ hr => hy ((mem_insert.mp (mem_erase.mp hr).2).resolve_left (mem_erase.mp hr).1)
  obtain ⟨z,hz,e⟩ := F.enlarge (show i ∈ T by simp [T])
    (fun z hz => (F.box_strip hs hi h hz).1) hx hy'
  obtain ⟨e1,e2,e3,hn⟩ := F.box_strip hs hi h hz
  rcases e with rfl|rfl
  · exact ⟨e2,hn⟩
  exact ⟨e3,F.off_next (hz (by simp [T])) hn (fun e => h.grid.a.diff
    (h.grid.free h.grid.a.left h.grid.a.right (e1.symm.trans e.symm)))⟩

theorem box_side (hs : Short W b) (hi : F.Isolated)
    (h : F.Box x i j k l m) (hy : j ∈ active y.val) (hk : k ∈ active y.val) :
    F.add x j ∉ active y.val := by
  let T := ({j,k,l} : Finset I)
  have hx : T ⊆ active x.val := insert_subset h.grid.a.right
    (insert_subset h.grid.b.left (singleton_subset_iff.mpr h.grid.b.right))
  have hy' : T.erase l ⊆ active y.val := by
    intro r hr
    obtain ⟨hn,hm⟩ := mem_erase.mp hr
    simp only [T,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact hy
    · exact hk
    exact (hn rfl).elim
  obtain ⟨z,hz,e⟩ := F.enlarge (show l ∈ T by simp [T])
    (fun z hz => (F.box_slab hs hi h hz).1) hx hy'
  obtain ⟨e1,hn⟩ := F.box_slab hs hi h hz
  rcases e with rfl|rfl
  · exact hn
  exact F.off_next (hz (by simp [T])) hn (fun e => h.grid.jl
    (h.grid.free h.grid.a.right h.grid.b.right (e.trans e1)))


end FiveSlice

end RankCompetition.NR01.Odd.Slice
