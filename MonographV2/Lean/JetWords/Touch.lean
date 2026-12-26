import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.NormNum

/-!
Chapter 6, §6.9. Take the closed horizontal section after forming the
closure. An overlap here is with a component of the entire complement.
-/
namespace JetWords.Gap
open Set

def overlap (H : Set ℝ) (l r : ℝ) : Prop :=
  ∃ t ∈ Hᶜ, (Ioo l r ∩ connectedComponentIn Hᶜ t).Nonempty

theorem overlap_iff (H : Set ℝ) (l r : ℝ) :
    overlap H l r ↔ ∃ z ∈ Ioo l r, z ∉ H := by
  constructor
  · rintro ⟨t, _, z, hz, hc⟩
    exact ⟨z, hz, connectedComponentIn_subset Hᶜ t hc⟩
  · rintro ⟨z, hz, hm⟩
    exact ⟨z, hm, z, hz, mem_connectedComponentIn hm⟩

/-- Both endpoints belong to the same component precisely when no
open complementary interval meets the projection. -/
theorem no_overlap_iff_closed_component {H : Set ℝ} (hH : IsClosed H)
    {l r : ℝ} (hlr : l < r) :
    ¬ overlap H l r ↔ ∃ x ∈ H, Icc l r ⊆ connectedComponentIn H x := by
  rw [overlap_iff]
  constructor
  · intro hn
    have hs : Ioo l r ⊆ H := by
      intro z hz
      by_contra hm
      exact hn ⟨z, hz, hm⟩
    have hclosed : Icc l r ⊆ H := by
      rw [← closure_Ioo hlr.ne]
      exact closure_minimal hs hH
    have hl : l ∈ Icc l r := left_mem_Icc.mpr hlr.le
    exact ⟨l, hclosed hl, isPreconnected_Icc.subset_connectedComponentIn hl hclosed⟩
  · rintro ⟨x, _, hx⟩ ⟨z, hz, hm⟩
    exact hm (connectedComponentIn_subset H x (hx (Ioo_subset_Icc_self hz)))

theorem no_overlap_iff_same_component {H : Set ℝ} (hH : IsClosed H)
    {l r : ℝ} (hlr : l < r) :
    ¬ overlap H l r ↔ l ∈ H ∧ r ∈ connectedComponentIn H l := by
  rw [no_overlap_iff_closed_component hH hlr]
  constructor
  · rintro ⟨x, _, hx⟩
    have hsub : Icc l r ⊆ H := hx.trans (connectedComponentIn_subset H x)
    have hl : l ∈ Icc l r := left_mem_Icc.mpr hlr.le
    exact ⟨hsub hl, isPreconnected_Icc.subset_connectedComponentIn hl hsub
      (right_mem_Icc.mpr hlr.le)⟩
  · rintro ⟨hl, hr⟩
    exact ⟨l, hl, isPreconnected_connectedComponentIn.ordConnected.out
      (mem_connectedComponentIn hl) hr⟩

/-- For a chamber O, membership in the horizontal section depends only on
the second coordinate. This version concerns points of the actual chamber. -/
theorem strip_miss_iff_component {H : Set ℝ} (hH : IsClosed H)
    {O : Set (ℝ × ℝ)} {l r : ℝ} (hlr : l < r) (proj : Prod.snd '' O = Ioo l r) :
    (¬ ∃ t ∈ Hᶜ, (O ∩ Prod.snd ⁻¹' connectedComponentIn Hᶜ t).Nonempty) ↔
    ∃ x ∈ H, Icc l r ⊆ connectedComponentIn H x := by
  rw [← no_overlap_iff_closed_component hH hlr]
  unfold overlap
  rw [← proj]
  apply not_congr
  constructor
  · rintro ⟨t, ht, z, hz, hmiss⟩
    exact ⟨t, ht, z.2, ⟨z, hz, rfl⟩, hmiss⟩
  · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, hmiss⟩
    exact ⟨t, ht, z, hz, hmiss⟩

/-- A pair of separate covered endpoints does not suffice. -/
theorem endpoints_insufficient :
    ∃ H : Set ℝ, IsClosed H ∧ 0 ∈ H ∧ 1 ∈ H ∧ overlap H 0 1 := by
  refine ⟨{0, 1}, (Set.finite_singleton (1:ℝ)).insert 0 |>.isClosed, by simp, by simp, ?_⟩
  rw [overlap_iff]
  exact ⟨1/2, by norm_num, by norm_num⟩

#print axioms overlap_iff
#print axioms no_overlap_iff_closed_component
#print axioms no_overlap_iff_same_component
#print axioms strip_miss_iff_component
#print axioms endpoints_insufficient
end JetWords.Gap
