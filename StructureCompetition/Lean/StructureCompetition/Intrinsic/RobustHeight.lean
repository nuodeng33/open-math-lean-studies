module

public import StructureCompetition.Intrinsic.LiftingMap
public import StructureCompetition.StableCore.Glaeser

/-! Openness at height zero and the exact robust locus under the local lifting condition. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace HeightRule
variable {P ι : Type*} [TopologicalSpace P] (c : HeightRule P ι) (k : ℕ)

variable {Y : Type*} [TopologicalSpace Y] {f : P → Y}

lemma zero_or_positive (z : c.space k) :
    z = c.base k (c.project k z) ∨ z ∈ c.positive k := by
  rcases z.val.2.property.1.eq_or_lt with h|h
  · exact Or.inl (Subtype.ext (Prod.ext rfl (Subtype.ext h.symm)))
  exact Or.inr h

theorem base_open_iff (x : P) :
    c.base k x ∈ openLocus (f ∘ c.project k) ↔ x ∈ openLocus f := by
  simp only [openLocus,mem_ofPred_eq,IsOpenAtInTarget,range_comp_of_surjective f (c.onto k)]
  constructor
  · intro h U hu
    have hv : c.project k ⁻¹' U ∈ 𝓝 (c.base k x) := (c.continuous_project k).continuousAt hu
    refine mem_of_superset (h _ hv) ?_
    exact fun _ ⟨a,ha,e⟩ => ⟨_,ha,e⟩
  intro h U hu
  refine mem_of_superset (h _ ((c.continuous_base k).continuousAt hu)) ?_
  exact fun _ ⟨a,ha,e⟩ => ⟨c.base k a,ha,e⟩

theorem positive_robust [Finite ι] (h : c.Lifts k f (closure (range f))) :
    c.positive k ⊆ robustLocus (f ∘ c.project k) := by
  apply interior_maximal _ (c.positive_open k)
  intro z hz U hu
  rw [range_comp_of_surjective f (c.onto k)]
  exact mem_of_superset (c.positive_push k h hz hu) (image_mono inter_subset_left)

theorem robust_eq [Finite ι] (h : c.Lifts k f (closure (range f))) :
    robustLocus (f ∘ c.project k) =
      c.positive k ∪ c.base k '' robustLocus f := by
  refine Set.Subset.antisymm ?_ (union_subset (c.positive_robust k h) ?_)
  · intro z hz
    rcases c.zero_or_positive k z with he|hp
    · right
      refine ⟨c.project k z,mem_interior_iff_mem_nhds.mpr ?_,he.symm⟩
      have hm := mem_interior_iff_mem_nhds.mp hz
      rw [he] at hm
      exact mem_of_superset ((c.continuous_base k).continuousAt hm)
        (fun x hx => (c.base_open_iff k x).mp hx)
    exact Or.inl hp
  rintro _ ⟨x,hx,rfl⟩
  refine mem_interior_iff_mem_nhds.mpr ?_
  have hk : c.project k ⁻¹' openLocus f ∈ 𝓝 (c.base k x) :=
    (c.continuous_project k).continuousAt (mem_interior_iff_mem_nhds.mp hx)
  refine mem_of_superset hk (fun z hz => ?_)
  rcases c.zero_or_positive k z with he|hp
  · exact he.symm ▸ (c.base_open_iff k _).mpr hz
  exact robustLocus_subset_openLocus _ (c.positive_robust k h hp)

end HeightRule

end
end StructureCompetition.Intrinsic
