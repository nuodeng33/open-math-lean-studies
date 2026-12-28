module

public import StructureCompetition.Intrinsic.HeightSlack

/-! Local lifting on the active constraints gives openness on the whole positive part. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace HeightRule
variable {P ι : Type*} [TopologicalSpace P] (c : HeightRule P ι) (k : ℕ)

variable {Y : Type*} [TopologicalSpace Y] {f : P → Y} {L : Set Y}

def Lifts (f : P → Y) (L : Set Y) :=
  ∀ x ∈ c.domain, ∀ U ∈ 𝓝 x, f '' (U ∩ c.testSet k x) ∈ 𝓝[L] (f x)

lemma test_mono {j : ℕ} (hkj : k ≤ j) (x : P) :
    c.testSet k x ⊆ c.testSet j x := by
  rintro y ⟨hy,h⟩
  exact ⟨hy,fun i hi => (pow_le_pow_of_le_one (c.nh i y) (c.cap i y) hkj).trans (h i hi)⟩

theorem lifts_mono {j : ℕ} (hkj : k ≤ j) (h : c.Lifts k f L) : c.Lifts j f L := by
  intro x hx U hu
  exact mem_of_superset (h x hx U hu)
    (image_mono (inter_subset_inter_right U (c.test_mono k hkj x)))

theorem positive_push [Finite ι] (h : c.Lifts k f L) {z : c.space k}
    (hz : z ∈ c.positive k) {U : Set (c.space k)} (hu : U ∈ 𝓝 z) :
    (f ∘ c.project k) '' (U ∩ c.positive k) ∈ 𝓝[L] (f (c.project k z)) := by
  obtain ⟨W,hw,sub⟩ := c.neighborhood_lower k hz hu
  rw [Set.image_comp]
  exact mem_of_superset (h _ (c.positive_subset k ⟨z,hz,rfl⟩) W hw) (image_mono sub)

theorem positive_open_map [Finite ι] (h : c.Lifts k f univ) :
    IsOpenMap (fun z : c.positive k => f (c.project k z.val)) := by
  intro U ho
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨V,hv,sub⟩ := (mem_nhds_subtype _ _ _).mp (ho.mem_nhds hz)
  have hh := c.positive_push k h z.property hv
  rw [nhdsWithin_univ] at hh
  refine mem_of_superset hh ?_
  rintro _ ⟨w,⟨hw,hpos⟩,rfl⟩
  exact ⟨⟨w,hpos⟩,sub hw,rfl⟩

end HeightRule

end
end StructureCompetition.Intrinsic
