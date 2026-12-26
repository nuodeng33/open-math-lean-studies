module

public import RankCompetition.NR01.OddNear

/-!
# A repeated incoming facet in a slice with five more coordinates than dimensions

The argument uses coordinates alone. The face description records exactly
which one of the indicated labels is omitted by each simplex vertex.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

/-- Two distinct vertices cannot lie beyond the same vertex on one
half-line. No projection hypothesis enters this statement. -/
theorem same_ray {x y z : Points W b} {i : I} (hi : i ∈ active x.val)
    (hy : i ∉ active y.val) (hz : i ∉ active z.val)
    (hxy : ∀ j ∈ active x.val, j ≠ i → j ∈ active y.val)
    (hxz : ∀ j ∈ active x.val, j ≠ i → j ∈ active z.val) : y = z := by
  have py : 0 < y.val i := (y.property.1.2 i).lt_of_ne fun h => hy (mem_active.mpr h.symm)
  have pz : 0 < z.val i := (z.property.1.2 i).lt_of_ne fun h => hz (mem_active.mpr h.symm)
  have e : z.val i • (y.val - x.val) = y.val i • (z.val - x.val) := by
    apply sub_eq_zero.mp
    refine x.property.2 _ (W.sub_mem
      (W.smul_mem _ (diff_mem y.property.1.1 x.property.1.1))
      (W.smul_mem _ (diff_mem z.property.1.1 x.property.1.1))) ?_
    intro j hj
    by_cases h : j = i
    · subst j
      simp [mem_active.mp hi, mul_comm]
    · simp [mem_active.mp hj, mem_active.mp (hxy j hj h), mem_active.mp (hxz j hj h)]
  have le (v w : Points W b) (hv : 0 < v.val i)
      (eq : w.val i • (v.val - x.val) = v.val i • (w.val - x.val)) :
      w.val i ≤ v.val i := by
    have hn : ∃ j ∈ active v.val, j ∉ active x.val := by
      by_contra! h
      have he := v.property.unique x.property.1.1 fun j => h j
      exact hv.ne' ((congrFun he i).trans (mem_active.mp hi))
    obtain ⟨j, hjv, hjx⟩ := hn
    have px := (x.property.1.2 j).lt_of_ne fun h => hjx (mem_active.mpr h.symm)
    have ej := congrFun eq j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mem_active.mp hjv] at ej
    apply le_of_mul_le_mul_right _ px
    nlinarith [mul_nonneg hv.le (w.property.1.2 j)]
  have he := le_antisymm (le y z py e) (le z y pz e.symm)
  rw [he] at e
  exact Subtype.ext (sub_left_inj.mp
    (smul_right_injective _ py.ne' e))

def Linked (x y : Points W b) : Prop :=
  ∃ i ∈ active x.val, i ∉ active y.val ∧
    ∀ j ∈ active x.val, j ≠ i → j ∈ active y.val

structure Star (x : Points W b) where
  next : I → Points W b
  entered : I → I
  enters : ∀ i ∈ active x.val, entered i ∉ active x.val
  omits : ∀ i ∈ active x.val, i ∉ active (next i).val
  kept : ∀ i ∈ active x.val, ∀ j ∈ active x.val, j ≠ i → j ∈ active (next i).val
  adds : ∀ i ∈ active x.val, entered i ∈ active (next i).val

theorem Rich.stars (hs : Rich W b) (hW : NoRay W)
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

theorem Star.full {x : Points W b} (s : Star x) (hs : Rich W b)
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

/-- The simplex vertices exhaust all possible omissions from U. Labels
outside L cannot be omitted by any other vertex containing the rest of U. -/
structure Packet (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) where
  U : Finset I
  L : Finset I
  big : U.card = finrank ℝ W + 1
  subset : L ⊆ U
  three : 3 ≤ L.card
  v : I → Points W b
  act : ∀ i ∈ L, active (v i).val = U.erase i
  full : ∀ k ∈ U \ L, ∀ y : Points W b, ¬U.erase k ⊆ active y.val

theorem Rich.packet (hs : Rich W b) (hW : NoRay W)
    (x : Points W b) :
    ∃ P : Packet W b, ∀ i ∈ P.L, P.v i = x ∨ Linked x (P.v i) := by
  obtain ⟨s⟩ := hs.stars hW x
  have hlt : (active x.val)ᶜ.card < (active x.val).card := by
    rw [card_compl, hs.card, hs.labels]
    have := hs.dim
    omega
  obtain ⟨i, hi, j, hj, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := s.entered)
    hlt (fun k hk => mem_compl.mpr (s.enters k hk))
  let a := s.entered i
  let U := insert a (active x.val)
  let L := insert a ((active x.val).filter fun k => s.entered k = a)
  let v (k : I) := if k = a then x else s.next k
  have ha : a ∉ active x.val := s.enters i hi
  have hu : U.card = finrank ℝ W + 1 := by
    unfold U
    rw [card_insert_of_notMem ha, hs.card]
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
      simp only [v, h, ite_false, s.full hs h'.1, h'.2, U]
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

end RankCompetition.NR01.Odd.Slice
