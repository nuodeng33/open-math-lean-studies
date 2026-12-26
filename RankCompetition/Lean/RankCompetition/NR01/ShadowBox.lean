module

public import RankCompetition.NR01.ShadowEnlarge

/-!
# The remaining direction of a matched pentagon pair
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

theorem no_cross (hs : Short W b) (hi : F.Isolated) (h : F.Double x i j k l)
    (ha : F.FarTip x i j k) (hb : F.FarTip x k l i) : False := by
  have e := (F.turn_at_square h.a.left h.b.left h.ik (F.far_square hs ha)).1
  have p := F.fork_rebase (F.far_fork hs ha).swap
  have q := F.fork_rebase (F.far_fork hs hb).swap
  change F.Fork (F.next (F.next x i) k) (F.turn x i k) j at p
  change F.Fork (F.next (F.next x k) i) (F.turn x k i) l at q
  rw [e,F.far_square hs ha] at p
  rw [F.far_square hs hb] at q
  rcases hi _ _ q.left _ q.right q.diff q.common _ p.left _ p.right p.diff p.common with e'|e'
  · exact h.ik (h.free h.a.left h.b.left e'.symm)
  exact F.add_fresh h.b.left h.b.right e'

structure Box (x : Points W b) (i j k l m : I) : Prop where
  grid : F.Double x i j k l
  far : F.FarTip x i j m
  m_k : m ≠ k
  ml : m ≠ l

theorem box_exists (hs : Short W b) (hi : F.Isolated) (hx : F.Free x) :
    ∃ i j k l m, F.Box x i j k l m := by
  obtain ⟨i,j,k,l,h⟩ := F.double_exists hs hi hx
  obtain ⟨u,ha⟩ := F.far_exists hs hx h.a
  obtain ⟨v,hb⟩ := F.far_exists hs hx h.b
  by_cases hu : u = k ∨ u = l
  · refine ⟨k,l,i,j,v,F.double_reverse h,hb,?_,?_⟩
    · intro he
      subst v
      rcases hu with rfl|rfl
      · exact F.no_cross hs hi h ha hb
      exact F.no_cross hs hi (F.double_right h) ha (F.far_flip hs hb)
    intro he
    subst v
    rcases hu with rfl|rfl
    · exact F.no_cross hs hi (F.double_left h) (F.far_flip hs ha) hb
    exact F.no_cross hs hi (F.double_right (F.double_left h)) (F.far_flip hs ha)
      (F.far_flip hs hb)
  exact ⟨i,j,k,l,u,h,ha,fun e => hu (Or.inl e),fun e => hu (Or.inr e)⟩

theorem box_left (hs : Short W b) (h : F.Box x i j k l m) : F.Box x j i k l m :=
  ⟨F.double_left h.grid,F.far_flip hs h.far,h.m_k,h.ml⟩

theorem box_right (h : F.Box x i j k l m) : F.Box x i j l k m :=
  ⟨F.double_right h.grid,h.far,h.ml,h.m_k⟩

theorem box_list (h : F.Box x i j k l m) : active x.val = {i,j,k,l,m} := by
  symm
  apply eq_of_subset_of_card_le
    (insert_subset h.grid.a.left (insert_subset h.grid.a.right
      (insert_subset h.grid.b.left (insert_subset h.grid.b.right
        (singleton_subset_iff.mpr h.far.other)))))
  rw [F.full.card,card_insert_of_notMem (by simp [h.grid.a.diff,h.grid.ik,h.grid.il,h.far.ki.symm]),
    card_insert_of_notMem (by simp [h.grid.jk,h.grid.jl,h.far.kj.symm]),
    card_insert_of_notMem (by simp [h.grid.b.diff,h.m_k.symm]),
    card_insert_of_notMem (by simp [h.ml.symm]),card_singleton]

theorem box_flat (hs : Short W b) (hi : F.Isolated) (h : F.Box x i j k l m) : F.Flat x m := by
  refine ⟨h.far.other,?_⟩
  intro r hr hn
  have ha := h.grid.a
  have hb := h.grid.b
  apply F.turned h.far.other hr hn.symm
  intro he
  have he' := F.bent_flip he
  rw [F.box_list h] at hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact h.far.kj (F.matching hs hi h.grid.free ha he')
  · exact h.far.ki (F.matching hs hi h.grid.free (F.bent_flip ha) he')
  · exact h.ml (F.matching hs hi h.grid.free hb he')
  · exact h.m_k (F.matching hs hi h.grid.free (F.bent_flip hb) he')
  exact hn rfl

theorem box_next (hs : Short W b) (hi : F.Isolated) (h : F.Box x i j k l m) :
    F.Box (F.next x m) i j k l (F.add x m) := by
  have hx := h.grid.free
  have hy := F.flat_free hx (F.box_flat hs hi h)
  have ha := F.persists hs hi hx h.grid.a h.far.other h.far.ki h.far.kj
  have hb := F.persists hs hi hx h.grid.b h.far.other h.m_k h.ml
  have ht := (F.turn_at_square h.far.left h.far.other h.far.ki.symm (F.far_square hs h.far)).1
  have hp := (F.far_fork hs h.far).swap
  have he : F.turn (F.next x m) i j = F.add (F.next x m) (F.add x m) := by
    unfold turn
    rw [← ht,F.back_add h.far.other]
    exact (F.fork_rebase hp).common.symm.trans (F.back_add hp.left)
  have hfr (r : I) (hr : r ∈ active x.val) := F.add_fresh h.far.other hr
  exact ⟨⟨hy,ha,hb,h.grid.ik,h.grid.il,h.grid.jk,h.grid.jl⟩,
    ⟨ha,hy,(F.star x).adds _ h.far.other,hfr _ h.far.left,hfr _ h.far.right,he⟩,
    hfr _ h.grid.b.left,hfr _ h.grid.b.right⟩


end FiveSlice

end RankCompetition.NR01.Odd.Slice
