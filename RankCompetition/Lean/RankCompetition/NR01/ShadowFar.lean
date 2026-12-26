module

public import RankCompetition.NR01.ShadowBend

/-!
# The matching of pentagonal corners at a free vertex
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


variable {k l : I}

/-- The label acting as the opposite tip for a pentagonal corner. -/
structure FarTip (x : Points W b) (i j k : I) : Prop extends F.Bent x i j where
  free : F.Free x
  other : k ∈ active x.val
  ki : k ≠ i
  kj : k ≠ j
  via : F.turn x i j = F.add x k

theorem far_exists (hs : Short W b) (hx : F.Free x) (h : F.Bent x i j) :
    ∃ k, F.FarTip x i j k := by
  have hi := h.left
  have hj := h.right
  have ha : F.add x i ≠ F.add x j := fun e => h.diff (hx hi hj e)
  obtain ⟨T,D,rfl,rfl,rfl⟩ := F.bent_belt hs h ha
  obtain ⟨k,hk,e⟩ := F.onto_inactive hx (D.not_adjacent 0 3 (by decide) (by decide))
  have ht : F.turn (D.pt 0) (D.d 0) (D.d 1) = D.d 3 := by
    unfold turn
    rw [D.advance F]
    exact D.side_label F 1
  refine ⟨k,h,hx,hk,?_,?_,ht.trans e.symm⟩
  · intro he
    have h3 := e.symm.trans ((congrArg (F.add _) he).trans (D.side_label F 0))
    exact (by decide : (3:Fin 5) ≠ 2) (D.injective h3)
  intro he
  exact h.turn_ne (ht.trans (e.symm.trans (congrArg _ he)))

theorem far_flip (hs : Short W b) (h : F.FarTip x i j k) : F.FarTip x j i k :=
  ⟨F.bent_flip h.toBent,h.free,h.other,h.kj,h.ki,
   (F.bent_turn hs h.toBent (fun e => h.diff (h.free h.left h.right e))).symm.trans h.via⟩

theorem far_belt (hs : Short W b) (h : F.FarTip x i j k) :
    ∃ T : Finset I, ∃ D : Belt W b T 5,
      D.Warped F k ∧ D.pt 0 = x ∧ D.d 0 = i ∧ D.d 1 = j := by
  obtain ⟨T,D,rfl,rfl,rfl⟩ := F.bent_belt hs h.toBent (fun e => h.diff (h.free h.left h.right e))
  have hk := h.other
  have hact : active (D.pt 0).val = insert (D.d 0) (insert (D.d 1) T) := D.act 0
  rw [hact] at hk
  have hkm := (mem_insert.mp ((mem_insert.mp hk).resolve_left h.ki)).resolve_left h.kj
  have ht : D.tip F k 0 = D.d 3 := by
    rw [Belt.tip,← h.via,turn,D.advance F]
    exact D.side_label F 1
  exact ⟨T,D,D.warp F hs hkm ht,rfl,rfl,rfl⟩

theorem far_square (hs : Short W b) (h : F.FarTip x i j k) :
    F.turn x i k = F.add x k := by
  obtain ⟨T,D,hw,rfl,rfl,rfl⟩ := F.far_belt hs h
  unfold turn
  rw [D.advance F]
  exact hw.one.trans hw.zero.symm

theorem far_fork (hs : Short W b) (h : F.FarTip x i j k) : F.Fork (F.next x i) j k :=
  ⟨F.keeps h.left h.right h.diff.symm,F.keeps h.left h.other h.ki,h.kj.symm,
    h.via.trans (F.far_square hs h).symm⟩

theorem matching (hs : Short W b) (hi : F.Isolated)
    (hx : F.Free x) (h : F.Bent x i j) (g : F.Bent x i l) : l = j := by
  obtain ⟨k,hk⟩ := F.far_exists hs hx h
  obtain ⟨r,hr⟩ := F.far_exists hs hx g
  have p := F.far_fork hs hk
  have q := F.far_fork hs hr
  rcases hi _ _ p.left _ p.right p.diff p.common _ q.left _ q.right q.diff q.common with e|e
  · exact e
  subst l
  exact (g.turn_ne (F.far_square hs hk)).elim

theorem square_else (hs : Short W b) (hi : F.Isolated) (hx : F.Free x)
    (h : F.Bent x i j) (hl : l ∈ active x.val) (hil : i ≠ l) (hlj : l ≠ j) :
    F.turn x i l = F.add x l :=
  F.turned h.left hl hil (fun g => hlj (F.matching hs hi hx h g))

theorem far_misses (hs : Short W b) (hi : F.Isolated) (h : F.FarTip x i j k)
    (hl : l ∈ active x.val) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    {z : Points W b}
    (hz : ∀ r ∈ active x.val, r ≠ i → r ≠ j → r ≠ k → r ∈ active z.val) :
    F.add x l ∉ active z.val := by
  obtain ⟨T,D,hw,rfl,rfl,rfl⟩ := F.far_belt hs h
  have hact : active (D.pt 0).val = insert (D.d 0) (insert (D.d 1) T) := D.act 0
  rw [hact] at hl
  have hl' := (mem_insert.mp ((mem_insert.mp hl).resolve_left hli)).resolve_left hlj
  have ht : T.erase k ⊆ active z.val := by
    intro r hr
    obtain ⟨hn,hm⟩ := mem_erase.mp hr
    exact hz r (D.mem 0 hm) (fun e => D.off _ (e ▸ hm)) (fun e => D.off _ (e ▸ hm)) hn
  exact fun e => D.warp_spare F hs hi hw hl' hlk.symm 0 (D.warp_subset F hs hw ht e)


end FiveSlice

end RankCompetition.NR01.Odd.Slice
