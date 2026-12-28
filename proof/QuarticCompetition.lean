module
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! MF-25, chapter 6. Source: QUARTIC-COMPETITION.md, §§1–2, (1),(4).
The ambient metric is genuinely Euclidean, not the default max norm on a product.
No identification with the original 32 circuit histories is assumed to be proved. -/
namespace MF25.ChapterSix.Quartic
open Set Metric
abbrev Base := EuclideanSpace ℝ (Fin 51) -- N5,...,N54 and B
abbrev Full := WithLp 2 (Base × ℝ) -- x=(h,B); last factor A
def pair (x : Base) (a : ℝ) : Full := WithLp.toLp 2 (x,a)
def cyl (H : Set Base) : Set Full := {z | z.fst ∈ H}

theorem dist_same_height (x y : Base) (a : ℝ) :
    dist (pair x a) (pair y a) = dist x y := by
  rw [WithLp.prod_dist_eq_of_L2]
  change √(dist x y ^ 2 + dist a a ^ 2) = dist x y
  simp [Real.sqrt_sq dist_nonneg]

theorem cylinder_error (H : Set Base) (hH : H.Nonempty) (x : Base) (a : ℝ) :
    infDist (pair x a) (cyl H) = infDist x H := by
  have hc : (cyl H).Nonempty := by obtain ⟨y,hy⟩ := hH; exact ⟨pair y a,hy⟩
  apply le_antisymm
  · apply (le_infDist hH).2
    intro y hy
    rw [← dist_same_height x y a]
    exact infDist_le_dist_of_mem (show pair y a ∈ cyl H from hy)
  · apply (le_infDist hc).2
    intro w hw
    exact (infDist_le_dist_of_mem (show w.fst ∈ H from hw)).trans
      (WithLp.dist_fst_le (pair x a) w)

private theorem union_error {E : Type*} [PseudoMetricSpace E]
    (x : E) (s t : Set E) (hs : s.Nonempty) (ht : t.Nonempty) :
    infDist x (s ∪ t) = min (infDist x s) (infDist x t) := by
  apply le_antisymm
  · exact le_min (infDist_le_infDist_of_subset subset_union_left hs)
      (infDist_le_infDist_of_subset subset_union_right ht)
  · apply (le_infDist (hs.mono subset_union_left)).2
    intro w hw
    rcases hw with hw | hw
    · exact (min_le_left _ _).trans (infDist_le_dist_of_mem hw)
    · exact (min_le_right _ _).trans (infDist_le_dist_of_mem hw)

private theorem sup_min (c : ℝ) (f : ℝ → ℝ) (hf : BddAbove (range f)) :
    (⨆ a, min c (f a)) = min c (⨆ a, f a) := by
  apply le_antisymm
  · exact ciSup_le fun i => min_le_min_left c (le_ciSup hf i)
  · by_contra! h
    obtain ⟨i, hi⟩ := (lt_ciSup_iff hf).mp ((lt_min_iff.mp h).2)
    have hb : BddAbove (range (fun i => min c (f i))) :=
      ⟨c, by rintro _ ⟨i,rfl⟩; exact min_le_left _ _⟩
    exact (not_lt_of_ge (le_ciSup hb i)) (lt_min (lt_min_iff.mp h).1 hi)

/-- Equation (1). L is the whole reduced-space closure, not a closure of its slice.
The boundedness follows in the manuscript from LOW-PLANE-56's exterior cover. -/
theorem quartic_error (H : Set Base) (L : Set Full) (hH : H.Nonempty) (hL : L.Nonempty)
    (x : Base) (hb : BddAbove (range fun a : ℝ => infDist (pair x a) L)) :
    (⨆ a : ℝ, infDist (pair x a) (cyl H ∪ L)) =
      min (infDist x H) (⨆ a : ℝ, infDist (pair x a) L) := by
  obtain ⟨y, hy⟩ := hH
  simp_rw [union_error _ _ _ (show (cyl H).Nonempty from ⟨pair y 0,hy⟩) hL,
    cylinder_error H ⟨y,hy⟩]
  exact sup_min _ _ hb

abbrev Plane := ℝ × ℝ
def outside {ι : Type*} (l : ι → Plane →L[ℝ] ℝ) (c : ι → ℝ) : Set Plane :=
  {z | ∀ i, l i z ≠ c i}

/-- Each component of the complement of any union of complete affine lines is convex.
All directions, including vertical ones, are allowed; no finite-union hypothesis. -/
theorem chamber_convex {ι : Type*} (l : ι → Plane →L[ℝ] ℝ) (c : ι → ℝ) (z : Plane) :
    Convex ℝ (connectedComponentIn (outside l c) z) := by
  apply convex_iff_segment_subset.mpr
  intro u hu v hv
  set O := connectedComponentIn (outside l c) z
  have sub : O ⊆ outside l c := connectedComponentIn_subset _ _
  have signs (i : ι) : (l i u < c i ∧ l i v < c i) ∨ (c i < l i u ∧ c i < l i v) := by
    have no_cross (x y : Plane) (mx : x ∈ O) (my : y ∈ O)
        (hx : l i x ≤ c i) (hy : c i ≤ l i y) : False := by
      obtain ⟨w,hw,he⟩ := isPreconnected_connectedComponentIn.intermediate_value
        mx my (l i).continuous.continuousOn (show c i ∈ Icc (l i x) (l i y) from ⟨hx,hy⟩)
      exact sub hw i he
    rcases lt_or_gt_of_ne (sub hu i) with h | h
    · exact Or.inl ⟨h,lt_of_not_ge fun hv' => no_cross u v hu hv h.le hv'⟩
    · exact Or.inr ⟨h,lt_of_not_ge fun hv' => no_cross v u hv hu hv' h.le⟩
  have seg : segment ℝ u v ⊆ outside l c := by
    intro w hw i
    rcases signs i with ⟨hu',hv'⟩ | ⟨hu',hv'⟩
    · have cv := convex_halfSpace_lt (l i).toLinearMap.isLinear (c i)
      exact ne_of_lt ((convex_iff_segment_subset.mp cv hu' hv') hw)
    · have cv := convex_halfSpace_gt (l i).toLinearMap.isLinear (c i)
      exact ne_of_gt ((convex_iff_segment_subset.mp cv hu' hv') hw)
  change segment ℝ u v ⊆ connectedComponentIn (outside l c) z
  rw [connectedComponentIn_eq hu]
  exact (convex_segment (𝕜 := ℝ) u v).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ u v) seg

/-- Equation (4) with the component through an arbitrary missing point z.
The horizontal set H is in the B axis. -/
theorem missing_component {ι : Type*} (l : ι → Plane →L[ℝ] ℝ) (c : ι → ℝ)
    (H : Set ℝ) (z : Plane) (hz : z ∈ outside l c ∩ Prod.snd ⁻¹' Hᶜ) :
    connectedComponentIn (outside l c ∩ Prod.snd ⁻¹' Hᶜ) z =
      connectedComponentIn (outside l c) z ∩
        Prod.snd ⁻¹' connectedComponentIn Hᶜ z.2 := by
  let S := outside l c ∩ Prod.snd ⁻¹' Hᶜ
  have sub : connectedComponentIn S z ⊆ S := connectedComponentIn_subset _ _
  apply Set.Subset.antisymm
  · intro y hy
    constructor
    · exact connectedComponentIn_mono z inter_subset_left hy
    · have ic := isPreconnected_connectedComponentIn.image Prod.snd
          (continuous_snd.continuousOn : ContinuousOn Prod.snd (connectedComponentIn S z))
      exact ic.subset_connectedComponentIn ⟨z,mem_connectedComponentIn hz,rfl⟩
        (by rintro _ ⟨w,hw,rfl⟩; exact (sub hw).2) ⟨y,hy,rfl⟩
  · have cv : Convex ℝ (connectedComponentIn Hᶜ z.2) :=
      isPreconnected_connectedComponentIn.ordConnected.convex
    have cv' := (chamber_convex l c z).inter (cv.linear_preimage (LinearMap.snd ℝ ℝ ℝ))
    exact cv'.isPreconnected.subset_connectedComponentIn
      ⟨mem_connectedComponentIn hz.1,mem_connectedComponentIn hz.2⟩
      (fun _ h => ⟨connectedComponentIn_subset _ _ h.1,connectedComponentIn_subset Hᶜ z.2 h.2⟩)

/-- A joint component exists exactly when its projected tilted interval overlaps
the horizontal gap interval. Neither a continuous choice of inverse nor separate
hits at both endpoints is used. -/
theorem projected_overlap (O : Set Plane) (J : Set ℝ) :
    (O ∩ Prod.snd ⁻¹' J).Nonempty ↔ ((Prod.snd '' O) ∩ J).Nonempty := by
  constructor
  · rintro ⟨z,hz,hj⟩
    exact ⟨z.2,⟨z,hz,rfl⟩,hj⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,hj⟩
    exact ⟨z,hz,hj⟩

#print axioms quartic_error
#print axioms chamber_convex
#print axioms missing_component
#print axioms projected_overlap
end MF25.ChapterSix.Quartic
