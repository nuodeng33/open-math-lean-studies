module

public import RankCompetition.NR01.TransferNineWalk

/-! Five directions compete for four inactive coordinates
at a simple vertex, so every star has a simplex. One
unselected vertex spoils at most twenty-six radius-two
neighborhoods. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

theorem FullNine.stars (hs : FullNine W b) (hW : NoRay W)
    (x : Points W b) : Nonempty (Star x) := by
  obtain ⟨D, hd⟩ := directions_of_basis hs.simple
  have he (i : I) : ∃ (y : Points W b) (j : I), i ∈ active x.val →
      j ∉ active x.val ∧ i ∉ active y.val ∧
      (∀ k ∈ active x.val, k ≠ i → k ∈ active y.val) ∧ j ∈ active y.val := by
    by_cases hi : i ∈ active x.val
    · obtain ⟨y, _, _, _, hy, hk, j, hj, hjx⟩ := hd.pivot hW x hi
      exact ⟨y, j, fun _ => ⟨hjx, hy, hk, hj⟩⟩
    · exact ⟨x, i, fun h => (hi h).elim⟩
  choose p a hp using he
  exact ⟨⟨p, a, fun i h => (hp i h).1, fun i h => (hp i h).2.1,
    fun i h => (hp i h).2.2.1, fun i h => (hp i h).2.2.2⟩⟩

theorem Star.fullNine {x : Points W b} (s : Star x) (hs : FullNine W b)
    {i : I} (hi : i ∈ active x.val) :
    active (s.next i).val = (insert (s.entered i) (active x.val)).erase i := by
  have he : (insert (s.entered i) (active x.val)).erase i ⊆ active (s.next i).val := by
    intro j hj
    obtain ⟨hne, hm⟩ := mem_erase.mp hj
    rcases mem_insert.mp hm with rfl | h
    · exact s.adds i hi
    · exact s.kept i hi j h hne
  symm
  apply eq_of_subset_of_card_le he
  rw [hs.card]
  have h := card_erase_add_one (mem_insert_of_mem (b := s.entered i) hi)
  rw [card_insert_of_notMem (s.enters i hi), hs.card] at h
  omega

theorem FullNine.packet (hs : FullNine W b) (hr : Fintype.card I = 9) (hW : NoRay W)
    (x : Points W b) :
    ∃ P : Packet W b, ∀ i ∈ P.L, P.v i = x ∨ Linked x (P.v i) := by
  obtain ⟨s⟩ := hs.stars hW x
  have hlt : (active x.val)ᶜ.card < (active x.val).card := by
    rw [card_compl,hs.card,hr]
    decide
  obtain ⟨i, hi, j, hj, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := s.entered)
    hlt (fun k hk => mem_compl.mpr (s.enters k hk))
  let a := s.entered i
  let U := insert a (active x.val)
  let L := insert a ((active x.val).filter fun k => s.entered k = a)
  let v (k : I) := if k = a then x else s.next k
  have ha : a ∉ active x.val := s.enters i hi
  have hu : U.card = finrank ℝ W + 1 := by
    unfold U
    rw [card_insert_of_notMem ha, hs.card, hs.dim]
  have hsub : L ⊆ U := insert_subset_insert a (filter_subset _ _)
  have hthree : 3 ≤ L.card := by
    have hna : a ∉ ({i,j} : Finset I) := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact ha (h.symm ▸ hi)
      · exact ha ((mem_singleton.mp h).symm ▸ hj)
    have he : ({a,i,j} : Finset I) ⊆ L := by
      apply insert_subset (mem_insert_self _ _)
      exact insert_subset (mem_insert_of_mem (mem_filter.mpr ⟨hi,rfl⟩))
        (singleton_subset_iff.mpr (mem_insert_of_mem (mem_filter.mpr ⟨hj,e.symm⟩)))
    have h := card_le_card he
    rw [card_insert_of_notMem hna, card_insert_of_notMem (by simpa using ne : i ∉ ({j} : Finset I)),
      card_singleton] at h
    exact h
  refine ⟨⟨U, L, hu, hsub, hthree, v, ?_, ?_⟩, ?_⟩
  · intro k hk
    by_cases h : k = a
    · subst k
      simp [v, U, ha]
    · have h' := mem_filter.mp ((mem_insert.mp hk).resolve_left h)
      simp only [v, h, ite_false, s.fullNine hs h'.1, h'.2, U]
  · intro k hk y hy
    obtain ⟨hku,hkl⟩ := mem_sdiff.mp hk
    have hka : k ≠ a := fun e' => hkl (mem_insert.mpr (Or.inl e'))
    have hkx := (mem_insert.mp hku).resolve_left hka
    have hne : s.entered k ≠ a := fun he =>
      hkl (mem_insert_of_mem (mem_filter.mpr ⟨hkx, he⟩))
    have hey : U.erase k = active y.val := by
      apply eq_of_subset_of_card_le hy
      rw [hs.card]
      have := card_erase_add_one hku
      rw [hs.dim] at hu
      omega
    have he : s.next k = y := by
      apply same_ray hkx (s.omits k hkx) _ (s.kept k hkx)
      · intro l hl hn
        exact hy (mem_erase.mpr ⟨hn,mem_insert_of_mem hl⟩)
      · rw [← hey]
        exact notMem_erase _ _
    have hmem := s.adds k hkx
    rw [he, ← hey] at hmem
    exact s.enters k hkx ((mem_insert.mp (mem_erase.mp hmem).2).resolve_left hne)
  · intro k hk
    change k ∈ L at hk
    change v k = x ∨ Linked x (v k)
    by_cases h : k = a
    · exact Or.inl (by simp [v,h])
    · have hkx := (mem_filter.mp ((mem_insert.mp hk).resolve_left h)).1
      rw [show v k = s.next k by simp [v,h]]
      exact Or.inr ⟨k,hkx,s.omits k hkx,s.kept k hkx⟩

theorem FullNine.ball_card (hs : FullNine W b) (hW : NoRay W) (x : Points W b) :
    (ball x).card ≤ finrank ℝ W + 1 + finrank ℝ W * (finrank ℝ W - 1) := by
  have hcard (v : Points W b) : (neighbors v).card = finrank ℝ W :=
    neighbors_card hs.simple hW v
  have hsmall (y : Points W b) (hy : y ∈ neighbors x) : ((neighbors y).erase x).card ≤ finrank ℝ W - 1 := by
    have hx := (mem_neighbors.mp hy).reverse ((hs.card x).trans (hs.card y).symm)
    have he := card_erase_add_one (mem_neighbors.mpr hx)
    rw [hcard] at he
    omega
  have hfirst := card_insert_le x (neighbors x)
  rw [hcard] at hfirst
  have hsecond : ((neighbors x).biUnion fun y => (neighbors y).erase x).card ≤
      ∑ _y ∈ neighbors x, (finrank ℝ W - 1) := card_biUnion_le.trans (sum_le_sum hsmall)
  rw [sum_const,hcard,smul_eq_mul] at hsecond
  exact (card_union_le _ _).trans (Nat.add_le_add hfirst hsecond)

theorem FullNine.clean (hs : FullNine W b) (hW : NoRay W)
    (marks : Finset (Points W b))
    (hm : (Fintype.card (Points W b) - marks.card) *
      (finrank ℝ W + 1 + finrank ℝ W * (finrank ℝ W - 1)) < Fintype.card (Points W b)) :
    ∃ x : Points W b, ∀ y, y = x ∨ Linked x y →
      y ∈ marks ∧ ∀ z, Linked y z → z ∈ marks := by
  let dirt := marksᶜ.biUnion ball
  have hbad : dirt.card ≤ ∑ _v ∈ marksᶜ,
      (finrank ℝ W + 1 + finrank ℝ W * (finrank ℝ W - 1)) :=
    card_biUnion_le.trans (sum_le_sum fun v _ => hs.ball_card hW v)
  rw [sum_const,card_compl,smul_eq_mul] at hbad
  have hlt : dirt.card < Fintype.card (Points W b) := hbad.trans_lt hm
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card (s := dirt)
    (t := univ) (by rw [card_univ]; exact hlt)
  have avoid (v : Points W b) (hv : x ∈ ball v) : v ∈ marks := by
    by_contra hn
    exact hx (mem_biUnion.mpr ⟨v,mem_compl.mpr hn,hv⟩)
  have rev {u v : Points W b} (h : Linked u v) : Linked v u :=
    h.reverse ((hs.card u).trans (hs.card v).symm)
  refine ⟨x,?_⟩
  rintro y (rfl|h)
  · exact ⟨avoid _ (mem_union_left _ (mem_insert_self _ _)),
      fun _ hz => avoid _ (rev hz).mem_ball⟩
  · exact ⟨avoid _ (rev h).mem_ball,fun _ hz => avoid _ ((rev hz).two_step (rev h))⟩

theorem NineSlice.clean (F : NineSlice W b) {n : ℕ}
    (M : Picture n W b) (hn : 29 ≤ n) :
    ∃ P : Packet W b, P.Marked M := by
  obtain ⟨x,hx⟩ := F.full.clean F.ray M.marks
    (by rw [F.full.size,F.full.dim,M.count];omega)
  obtain ⟨P,hP⟩ := F.full.packet F.labels F.ray x
  exact ⟨P,fun i hi => hx _ (hP i hi)⟩

end RankCompetition.NR01.Odd.Slice
