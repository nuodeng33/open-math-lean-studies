module

public import FixedXC.FinitePresentation

/-! Every geometric facet is cut out by a row of any presentation, including
presentations with redundant rows and lower-dimensional ambient slices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Presented

variable {d n : ℕ} {P F : Set (Point d)} {S : AffineSubspace ℝ (Point d)}
    {f : Fin n → Point d →ₗ[ℝ] ℝ} {b : Fin n → ℝ}

/-- Pick a point in the face where all rows that can be positive anywhere on
the face are positive simultaneously, using convexity of the face. -/
private theorem positive_on_face (h : Presented P S f b)
    (hf : IsFacet P F) :
    ∃ x ∈ F, ∀ i, f i x + b i = 0 → ∀ y ∈ F, f i y + b i = 0 := by
  let pos (x : Point d) := {i | 0 < f i x + b i}
  let T := pos '' F
  obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ := T.toFinite.exists_maximal (hf.nonempty.image pos)
  refine ⟨x, hx, fun i hzero y hy ↦ ?_⟩
  have hx' := ((h x).mp (hf.exposed.subset hx)).2
  have hy' := ((h y).mp (hf.exposed.subset hy)).2
  let z := (1/2 : ℝ) • x + (1/2 : ℝ) • y
  have hz : z ∈ F := hf.exposed.convex h.convex hx hy
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he (j) : f j z = (1/2 : ℝ) * f j x + (1/2 : ℝ) * f j y := by
    simp [z]
  have hsub : pos x ⊆ pos z := by
    intro j hj
    change 0 < f j x + b j at hj
    change 0 < f j z + b j
    linarith only [he j, hj, hy' j]
  have hrev : pos z ⊆ pos x := hmax ⟨z,hz,rfl⟩ hsub
  refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (hy' i)
  have hip : i ∈ pos z := by
    change 0 < f i z + b i
    linarith only [he i, hx' i, hpos]
  exact hzero.not_gt (hrev hip)

/-- Some constraint active on the whole face must be inactive at an
outside point. Otherwise a small step past the face would remain feasible. -/
private theorem detects_outside (h : Presented P S f b) (hf : IsFacet P F)
    {x y : Point d} (hx : x ∈ F) (hy : y ∈ P) (hy' : y ∉ F) :
    ∃ i, f i x + b i = 0 ∧ f i y + b i ≠ 0 := by
  by_contra! hz
  obtain ⟨a, ha, hplus, _⟩ := h.move (hf.exposed.subset hx) hy hz
  obtain ⟨g, hg, rfl⟩ := Facet.support hf.nonempty hf.exposed
  have hp : 0 < g y := (hg y hy).lt_of_ne (fun he ↦ hy' ⟨hy, he.symm⟩)
  have htest := hg _ hplus
  rw [Facet.decomp, map_add, map_smul, map_sub, smul_eq_mul] at htest
  have h₁ : g.linear x + g 0 = 0 := (Facet.decomp g x).symm.trans hx.2
  have h₂ : g.linear x < g.linear y := by linarith only [h₁, hp, Facet.decomp g y]
  linarith only [h₁, htest, mul_neg_of_pos_of_neg ha (sub_neg.mpr h₂)]

theorem facet_is_row (h : Presented P S f b) (hf : IsFacet P F) :
    ∃ i, {x ∈ P | f i x + b i = 0} = F := by
  obtain ⟨x, hx, hzero⟩ := h.positive_on_face hf
  obtain ⟨y, hy, hny⟩ := (Set.ssubset_iff_exists.mp hf.proper).2
  obtain ⟨i, hi, hn⟩ := h.detects_outside hf hx hy hny
  let G := {x ∈ P | f i x + b i = 0}
  have he : IsExposed ℝ P G := Facet.contact_exposed (P := P)
    (f := (f i).toAffineMap + AffineMap.const ℝ (Point d) (b i))
    (fun z hz ↦ ((h z).mp hz).2 i)
  have hp : G ⊂ P := ⟨fun _ h ↦ h.1, fun hs ↦ hn (hs hy).2⟩
  have hs : F ⊆ G := fun z hz ↦ ⟨hf.exposed.subset hz, hzero i hi z hz⟩
  exact ⟨i, Set.Subset.antisymm (hf.maximal _ he hp hs) hs⟩

theorem facets_subset (h : Presented P S f b) :
    facetSet P ⊆ Set.range (fun i ↦ {x ∈ P | f i x + b i = 0}) :=
  fun _ hf ↦ h.facet_is_row hf

theorem facets_finite (h : Presented P S f b) : (facetSet P).Finite :=
  (Set.finite_range _).subset h.facets_subset

theorem facetCount_le (h : Presented P S f b) : facetCount P ≤ n := by
  refine (Set.ncard_le_ncard h.facets_subset).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ (α := Fin n))).trans
    (by rw [Set.ncard_univ, Nat.card_fin])

end FixedXC.Presented
