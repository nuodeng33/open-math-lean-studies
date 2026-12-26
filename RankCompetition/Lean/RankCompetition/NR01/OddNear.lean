module

public import RankCompetition.NR01.OddEleven

/-!
# The first two deficits in the vertex count

These lemmas handle one or two extra vertices, including degeneracies.
The same local translation argument applies at budgets ten and eleven.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b c : I → ℝ}

/-- A nonsimple old vertex needs enough new vertices to cover all the
locally visible sets of labels. -/
theorem Preserves.simple_if (hp : Preserves W b c) (hc : Generic W c)
    (e : Points W b ↪ Points W c) (he : ∀ x, active (e x).val ⊆ active x.val)
    (hcov : ∀ S : Finset I, S.card + Fintype.card (Points W b) ≤ Fintype.card (Points W c) + 1 →
      ∃ y : Points W c, S ⊆ active y.val)
    (x : Points W b) : BasisSet W (active x.val) := by
  let group := univ.filter fun y : Points W c => active y.val ⊆ active x.val
  let other := (univ.erase x).image e
  have hdis : Disjoint group other := by
    apply disjoint_left.mpr
    intro y hy h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have hsub := (mem_filter.mp hy).2
    exact (mem_erase.mp hz).1 (Subtype.ext ((e z).property.2.unique
      z.property.1.1 x.property.1.1 fun _ hi =>
        (mem_active.mp (he z hi)).trans (mem_active.mp (hsub hi)).symm))
  have hother : other.card + 1 = Fintype.card (Points W b) := by
    unfold other
    rw [card_image_of_injective _ e.injective, card_erase_add_one (mem_univ _), card_univ]
  have hle := card_le_univ (group ∪ other)
  rw [card_union_of_disjoint hdis] at hle
  by_contra hn
  have hex (y : group) : ∃ i ∈ active x.val, i ∉ active y.val.val := by
    by_contra! h
    have hsub := (mem_filter.mp y.property).2
    have hEq : active x.val = active y.val.val := Subset.antisymm (fun i hi => h i hi) hsub
    rw [hEq] at hn
    exact hn (hc.basis y.val.property)
  choose missing hmi hmiss using hex
  let S := univ.image missing
  have hsize : S.card ≤ group.card := card_image_le.trans (by simp)
  have hS : S ⊆ active x.val := by
    intro i hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hi
    exact hmi y
  obtain ⟨y,hy⟩ := hcov S (by omega)
  obtain ⟨z,hz,hzx⟩ := hp.local_lift hc x.property y.property.1 hS hy
  let zz : group := ⟨z,mem_filter.mpr ⟨mem_univ _,hzx⟩⟩
  exact hmiss zz (hz (mem_image.mpr ⟨zz,mem_univ _,rfl⟩))

theorem faces_cover {k : ℕ} (hk : k ≤ Fintype.card I)
    (h : num W b k = (Fintype.card I).choose k)
    {S : Finset I} (hs : S.card ≤ k) :
    ∃ x : Points W b, S ⊆ active x.val := by
  obtain ⟨T,hst,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (by rw [card_univ]; exact hk)
  obtain ⟨x,hx⟩ := faces_full h ht
  exact ⟨x, hst.trans hx⟩

theorem generic_of_simple (simple : ∀ x : Points W b, BasisSet W (active x.val))
    {x : Points W b} {S : Finset I} (hs : S ⊆ active x.val) :
    Function.Surjective (restr W S) := by
  intro y
  obtain ⟨z,hz⟩ := evalOn_surjective S y
  obtain ⟨w,hw⟩ := (simple x).2 (evalOn I (active x.val) z)
  refine ⟨w, ?_⟩
  ext i
  exact (congrFun hw ⟨i.val,hs i.property⟩).trans (congrFun hz i)

/-- If all old vertices have independent active sets, no vertex splits. -/
theorem Preserves.same_size (hp : Preserves W b c) (hc : Generic W c)
    (hpos : ∀ i, 0 < c i) (simple : ∀ x : Points W b, BasisSet W (active x.val)) :
    Fintype.card (Points W b) = Fintype.card (Points W c) := by
  obtain ⟨e,he⟩ := hp.embedding hc hpos
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨x,hx⟩ := hp.specialize hc y.property
    have h₁ := eq_of_subset_of_card_le hx ((simple x).card.trans
      (hc.basis y.property).card.symm).le
    have h₂ := eq_of_subset_of_card_le (he x) ((simple x).card.trans
      (hc.basis (e x).property).card.symm).le
    exact ⟨x,active_injective W c (h₂.trans h₁.symm)⟩
  exact (Fintype.bijective_iff_injective_and_card e).mp ⟨e.injective,hs⟩ |>.2

structure Near (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) : Prop where
  dim : finrank ℝ W = 6
  lower : 75 ≤ Fintype.card (Points W b)
  upper : Fintype.card (Points W b) ≤ 77
  simple : ∀ x : Points W b, BasisSet W (active x.val)
  escape : ∀ U T : Finset I, U.card = 7 → T ⊆ U → T.card ≤ 2 →
    ∃ j ∉ U, ∃ x : Points W b, insert j T ⊆ active x.val

theorem Near.card (h : Near W b) (x : Points W b) :
    (active x.val).card = 6 := (h.simple x).card.trans h.dim

theorem many_triples (hr : Fintype.card I = 11) {J S : Finset I}
    (hs : S.card = 2) (hj : ∀ j ∈ J, j ∉ S)
    (hc : 165 < num W b 3 + J.card) :
    ∃ j ∈ J, ∃ x : Points W b, insert j S ⊆ active x.val := by
  by_contra! hn
  let bad := J.image fun j => insert j S
  have hinj : Set.InjOn (fun j => insert j S) (↑J : Set I) := by
    intro i hi j _ e
    have h : i ∈ insert j S := by rw [← show insert i S = insert j S from e]; simp
    exact (mem_insert.mp h).resolve_right (hj i hi)
  have hbad : bad.card = J.card := card_image_of_injOn hinj
  have hdis : Disjoint (faces W b 3) bad := by
    apply disjoint_left.mpr
    intro T ht hu
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hu
    obtain ⟨x,hx⟩ := (mem_faces.mp ht).2
    exact hn j hj' x hx
  have hsub : faces W b 3 ∪ bad ⊆ univ.powersetCard 3 := by
    intro T ht
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rcases mem_union.mp ht with h | h
    · exact (mem_faces.mp h).1
    obtain ⟨j,hj',rfl⟩ := mem_image.mp h
    rw [card_insert_of_notMem (hj j hj'), hs]
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdis, hbad, card_powersetCard, card_univ, hr,
    show Nat.choose 11 3 = 165 by decide] at hle
  exact hc.not_ge hle

theorem Generic.pairs (hg : Generic W c) (hW : NoRay W)
    (hr : Fintype.card I = 11) (hd : finrank ℝ W = 6)
    (hv : 75 ≤ Fintype.card (Points W c)) :
    num W c 2 = 55 ∧ 163 ≤ num W c 3 := by
  have h := hg.six_count hW hd
  have h₁ := num_le W c 1
  rw [hr,Nat.choose_one_right] at h₁
  have hi := incidence W c 2
  rw [hr] at hi
  norm_num at hi
  have hl : 159 ≤ num W c 3 := by omega
  have he : faces W c 2 = univ.powersetCard 2 := by
    refine Subset.antisymm (filter_subset _ _) ?_
    intro S hS
    have hs := (mem_powersetCard.mp hS).2
    obtain ⟨j,_,x,hx⟩ := many_triples (J := Sᶜ) (W := W) (b := c)
      hr hs (fun _ hmem => mem_compl.mp hmem) (by rw [card_compl,hr,hs]; omega)
    exact mem_faces.mpr ⟨hs,x,(subset_insert j S).trans hx⟩
  have h₂ : num W c 2 = 55 := by
    rw [num,he,card_powersetCard,card_univ,hr]
    decide
  exact ⟨h₂,by omega⟩

theorem near (hW : NoRay W) (hb : ∀ i, 0 < b i)
    (hr : Fintype.card I = 11) (hd : finrank ℝ W ≤ 6)
    (hsize : 75 ≤ Fintype.card (Points W b)) : Near W b := by
  obtain ⟨c, hc, hpos, hp⟩ := exists_generic W b hb
  obtain ⟨e,he⟩ := hp.embedding hc hpos
  have hle := Fintype.card_le_of_embedding e
  have hv := hsize.trans hle
  have hdim : finrank ℝ W = 6 := by
    by_contra ne
    have := hc.small_bound hW hr (by omega)
    omega
  obtain ⟨hmax,hfull⟩ := hc.six_bound hW hr hdim
  obtain ⟨hpair,hl⟩ := hc.pairs hW hr hdim hv
  have hs : ∀ x : Points W b, BasisSet W (active x.val) := by
    apply hp.simple_if hc e he
    intro S h
    by_cases ht : S.card ≤ 2
    · exact faces_cover (k := 2) (by rw [hr]; decide) (by rw [hr,hpair]; decide) ht
    · exact faces_full (W := W) (b := c) (k := 3)
        (by rw [hr,hfull (by omega)]; decide) (by omega)
  refine ⟨hdim,hsize,hle.trans hmax,hs,?_⟩
  intro U T hu htu ht
  obtain ⟨S,hts,hsu,hsc⟩ := exists_subsuperset_card_eq htu ht (by omega)
  obtain ⟨j,hj,y,hy⟩ := many_triples (W := W) (b := c) (J := Uᶜ) hr hsc
    (fun _ hj h => mem_compl.mp hj (hsu h)) (by rw [card_compl,hr,hu]; omega)
  obtain ⟨z,hz⟩ := hp.specialize hc y.property
  exact ⟨j,mem_compl.mp hj,z,(insert_subset_insert j hts).trans (hy.trans hz)⟩

/-- Common local hypotheses in dimensions six and seven. -/
structure Rich (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) : Prop where
  dim : 6 ≤ finrank ℝ W
  labels : Fintype.card I = finrank ℝ W + 5
  simple : ∀ x : Points W b, BasisSet W (active x.val)
  escape : ∀ U T : Finset I, U.card = finrank ℝ W + 1 → T ⊆ U → T.card ≤ 2 →
    ∃ j ∉ U, ∃ x : Points W b, insert j T ⊆ active x.val

theorem Rich.card (h : Rich W b) (x : Points W b) :
    (active x.val).card = finrank ℝ W := (h.simple x).card

theorem Near.rich (h : Near W b) (hr : Fintype.card I = 11) : Rich W b :=
  ⟨h.dim.ge, by rw [hr,h.dim],h.simple, fun U T hu =>
    h.escape U T (by rw [h.dim] at hu; exact hu)⟩

end RankCompetition.NR01.Odd.Slice
