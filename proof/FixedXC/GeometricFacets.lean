module

public import FixedXC.GeometricLift
public import FixedXC.Power

/-! Bounds with geometric input and output counts. A facet is a nonempty
maximal proper exposed face. The formulations are bounded, and the
projections equal the given finite hull. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

variable {d k n t : ℕ}

/-- Padding with trivial rows leaves the affine slice unchanged. -/
theorem Presented.pad {P : Set (Point d)} {S : AffineSubspace ℝ (Point d)}
    {f : Fin k → Point d →ₗ[ℝ] ℝ} {b : Fin k → ℝ} (h : Presented P S f b)
    (hk : k ≤ n) :
    ∃ (g : Fin n → Point d →ₗ[ℝ] ℝ) (c : Fin n → ℝ), Presented P S g c := by
  let g (i : Fin n) := if h : i.val < k then f ⟨i.val, h⟩ else 0
  let c (i : Fin n) := if h : i.val < k then b ⟨i.val, h⟩ else 0
  refine ⟨g, c, fun x ↦ ?_⟩
  rw [h x]
  apply and_congr_right
  intro _
  constructor
  · intro hf i
    by_cases hi : i.val < k
    · simpa [g, c, hi] using hf ⟨i.val,hi⟩
    · simp [g, c, hi]
  · intro hg j
    simpa [g, c, j.isLt] using hg (Fin.castLE hk j)

/-- The costs for `n` inequalities are precisely the costs for finite
nonempty polytopes with at most `n` distinct relative facets. -/
theorem facetCosts_eq_geometric (d n : ℕ) :
    facetCosts d n = {v | ∃ (t : ℕ) (p : Fin t → Point d), 0 < t ∧
      facetCount (convexHull ℝ (Set.range p)) ≤ n ∧
      extensionComplexity (convexHull ℝ (Set.range p)) = v} := by
  ext v
  constructor
  · rintro ⟨P, S, f, b, hne, hb, h, rfl⟩
    obtain ⟨t, p, ht, _, _, he⟩ := h.vertices hne hb
    exact ⟨t, p, ht, he.symm ▸ h.facetCount_le, congrArg extensionComplexity he⟩
  · rintro ⟨t, p, ht, hn, rfl⟩
    let _ : NeZero t := ⟨ht.ne'⟩
    obtain ⟨f, b, h⟩ := presented_of_facet_count p rfl
    obtain ⟨g, c, hg⟩ := h.pad hn
    exact ⟨_, _, g, c, (Set.range_nonempty p).convexHull,
      ((Set.finite_range p).isCompact_convexHull ℝ).isBounded, hg, rfl⟩

private theorem power_from_presentation (p : Fin t → Point d) (ht : 0 < t)
    {S : AffineSubspace ℝ (Point d)} {f : Fin n → Point d →ₗ[ℝ] ℝ} {b : Fin n → ℝ}
    (h : Presented (convexHull ℝ (Set.range p)) S f b) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - gain (d+1)) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) m := by
  let _ : NeZero t := ⟨ht.ne'⟩
  have hne := (Set.range_nonempty p).convexHull (𝕜 := ℝ)
  have hb := ((Set.finite_range p).isCompact_convexHull ℝ).isBounded
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by rw [Nat.cast_zero]; positivity, presented_formulation hne hb h⟩
  · exact power_facets hn hne hb h

/-- The input supplies a list of all geometric facets, with no inequalities
or coefficients given. Repeated facets in the list cause no difficulty. -/
theorem power_facet_list (p : Fin t → Point d) (ht : 0 < t) (F : Fin n → Set (Point d))
    (hF : Set.range F = facetSet (convexHull ℝ (Set.range p))) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - gain (d+1)) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) m := by
  obtain ⟨f, b, h, _⟩ := presented_of_facet_list p F hF
  exact power_from_presentation p ht h

/-- A facet-count bound directly from the geometry of a nonempty finite hull.
Finiteness of the set counted by `facetCount` is proved in `facetSet_finite`. -/
theorem power_geometric_facets (p : Fin t → Point d) (ht : 0 < t)
    (hn : facetCount (convexHull ℝ (Set.range p)) ≤ n) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - gain (d+1)) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) m := by
  obtain ⟨_, _, h⟩ := presented_of_facet_count p rfl
  obtain ⟨_, _, hg⟩ := h.pad hn
  exact power_from_presentation p ht hg

/-- A direct comparison between the numbers of distinct geometric facets
of two finite polytopes, with an exact linear projection from the second
onto the first. -/
theorem power_geometric_projection (p : Fin t → Point d) (ht : 0 < t) :
    ∃ (l u : ℕ) (q : Fin u → Point l) (π : Point l →ₗ[ℝ] Point d),
      0 < u ∧ Function.Injective q ∧
      (convexHull ℝ (Set.range q)).extremePoints ℝ = Set.range q ∧
      (facetCount (convexHull ℝ (Set.range q)) : ℝ) ≤
        2 * (facetCount (convexHull ℝ (Set.range p)) : ℝ) ^ (1 - gain (d+1)) ∧
      π '' convexHull ℝ (Set.range q) = convexHull ℝ (Set.range p) := by
  obtain ⟨m, hm, h⟩ := power_geometric_facets p ht le_rfl
  obtain ⟨l, u, q, π, hu, hi, he, hf, hp⟩ := h.geometric
  exact ⟨l, u, q, π, hu, hi, he, (Nat.cast_le.mpr hf).trans hm, hp⟩

theorem power_vertex_projection (p : Fin t → Point d) (ht : 0 < t) :
    ∃ (l u : ℕ) (q : Fin u → Point l) (π : Point l →ₗ[ℝ] Point d),
      0 < u ∧ Function.Injective q ∧
      (convexHull ℝ (Set.range q)).extremePoints ℝ = Set.range q ∧
      (facetCount (convexHull ℝ (Set.range q)) : ℝ) ≤
        2 * (t : ℝ) ^ (1 - gain (d+1)) ∧
      π '' convexHull ℝ (Set.range q) = convexHull ℝ (Set.range p) := by
  obtain ⟨m, hm, h⟩ := power_vertices ht p
  obtain ⟨l, u, q, π, hu, hi, he, hf, hp⟩ := h.geometric
  exact ⟨l, u, q, π, hu, hi, he, (Nat.cast_le.mpr hf).trans hm, hp⟩

end FixedXC
