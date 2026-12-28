module

public import StructureCompetition.Intrinsic.RobustHeight
public import StructureCompetition.StableCore.CoreEquivalence

/-! Exact stable and robust images under the active lifting condition. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace HeightRule
variable {P ι : Type*} [TopologicalSpace P] (c : HeightRule P ι) (k : ℕ)

variable {Y : Type*} [TopologicalSpace Y] {f : P → Y}

lemma zero_lifts_core {x : P} (hx : x ∈ stableCore f)
    {U : Set (c.space k)} (hu : U ∈ 𝓝 (c.base k x)) :
    (f ∘ c.project k) '' (U ∩ c.project k ⁻¹' stableCore f) ∈
      𝓝[closure (range f)] (f x) := by
  have h := (mem_glaeserStep_iff f (stableCore f) x).mp
    ((glaeserStep_stableCore f).symm ▸ hx)
  refine mem_of_superset (h.2 _ ((c.continuous_base k).continuousAt hu)) ?_
  rintro _ ⟨a,⟨ha,hf⟩,rfl⟩
  exact ⟨c.base k a,⟨ha,hf⟩,rfl⟩

theorem core_eq [Finite ι] (h : c.Lifts k f (closure (range f)))
    (hd : c.domain = stableCore f) :
    stableCore (f ∘ c.project k) = c.project k ⁻¹' stableCore f := by
  refine Set.Subset.antisymm ?_ ?_
  · exact fun z hz => image_stableCore_comp_subset f
      (c.continuous_project k) (c.onto k) ⟨z,hz,rfl⟩
  apply subset_stableCore_of_isOpenMap
  apply (isOpenMap_restrictToTarget_iff_subset_glaeserStep _ _).mpr
  intro z hz
  rcases c.zero_or_positive k z with he|hp
  · have hx : c.project k z ∈ stableCore f := hz
    rw [he,mem_glaeserStep_iff,range_comp_of_surjective f (c.onto k)]
    exact ⟨hx,fun _ hu => c.zero_lifts_core k hx hu⟩
  rw [mem_glaeserStep_iff,range_comp_of_surjective f (c.onto k)]
  refine ⟨hz,fun U hu => mem_of_superset (c.positive_push k h hp hu) ?_⟩
  refine image_mono (inter_subset_inter_right _ ?_)
  exact fun a ha => hd ▸ c.positive_subset k ⟨a,ha,rfl⟩

theorem robust_image [Finite ι] (hk : 0 < k) (h : c.Lifts k f (closure (range f)))
    (hd : c.domain = stableCore f) :
    c.project k '' robustLocus (f ∘ c.project k) = stableCore f := by
  refine Set.Subset.antisymm (image_robustLocus_comp_subset f
    (c.continuous_project k) (c.onto k)) ?_
  exact (c.positive_image k hk |>.trans hd).symm.subset.trans
    (image_mono (c.positive_robust k h))

theorem core_image [Finite ι] (hk : 0 < k) (h : c.Lifts k f (closure (range f)))
    (hd : c.domain = stableCore f) :
    c.project k '' stableCore (f ∘ c.project k) = stableCore f :=
  Set.Subset.antisymm (image_stableCore_comp_subset f (c.continuous_project k) (c.onto k))
    ((c.robust_image k hk h hd).symm.subset.trans (image_mono (robustLocus_subset_stableCore _)))

end HeightRule

end
end StructureCompetition.Intrinsic
