module

public import StructureCompetition.Intrinsic.RelativeTarget
public import StructureCompetition.Intrinsic.FullModel

/-! The relative robust locus at height zero and throughout the positive part. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Relative
open RealProjection SemiGeometry Geometric
variable {P Q Y : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]
  {f : P → Y} {q : Q → P} {L : Set Y} {M : Set P} {S : Set Q}
  {ι : Type} {c : HeightRule P ι} {k : ℕ}

lemma OpenRestriction.image (h : OpenRestriction (f ∘ q) L S) (hq : Continuous q) :
    OpenRestriction f L (q '' S) := by
  rintro _ ⟨x,hx,rfl⟩ U hu
  have hv : q ⁻¹' U ∈ 𝓝 x := hq.continuousAt hu
  refine mem_of_superset (h x hx _ hv) ?_
  exact fun _ ⟨y,⟨hy,hs⟩,eq⟩ => ⟨q y,⟨hy,⟨y,hs,rfl⟩⟩,eq⟩

lemma robust_open (f : P → Y) (L : Set Y) : OpenRestriction f L (Robust f L) :=
  fun x hx _ hu => (interior_subset hx : x ∈ OpenAt f L) _
    (inter_mem hu (isOpen_interior.mem_nhds hx))

lemma Largest.robust (h : Largest f L M) : Robust f L ⊆ M :=
  h.2 _ (robust_open f L)

lemma base_open (c : HeightRule P ι) (k : ℕ) (x : P) :
    c.base k x ∈ OpenAt (f ∘ c.project k) L ↔ x ∈ OpenAt f L := by
  constructor
  · intro h U hu
    have hv : c.project k ⁻¹' U ∈ 𝓝 (c.base k x) := (c.continuous_project k).continuousAt hu
    exact mem_of_superset (h _ hv) fun _ ⟨a,ha,e⟩ => ⟨_,ha,e⟩
  intro h U hu
  exact mem_of_superset (h _ ((c.continuous_base k).continuousAt hu))
    fun _ ⟨a,ha,e⟩ => ⟨c.base k a,ha,e⟩

theorem positive_robust [Finite ι] (hl : c.Lifts k f L) :
    c.positive k ⊆ Robust (f ∘ c.project k) L := by
  apply interior_maximal _ (c.positive_open k)
  exact fun _ hz _ hu =>
    mem_of_superset (c.positive_push k hl hz hu) (image_mono inter_subset_left)

theorem robust_eq [Finite ι] (hl : c.Lifts k f L) :
    Robust (f ∘ c.project k) L = c.positive k ∪ c.base k '' Robust f L := by
  refine Subset.antisymm ?_ (union_subset (positive_robust hl) ?_)
  · intro z hz
    rcases c.zero_or_positive k z with he|hp
    · right
      refine ⟨c.project k z,mem_interior_iff_mem_nhds.mpr ?_,he.symm⟩
      have hm := mem_interior_iff_mem_nhds.mp hz
      rw [he] at hm
      exact mem_of_superset ((c.continuous_base k).continuousAt hm)
        (fun x hx => (base_open c k x).mp hx)
    exact Or.inl hp
  rintro _ ⟨x,hx,rfl⟩
  refine mem_interior_iff_mem_nhds.mpr ?_
  have hk : c.project k ⁻¹' OpenAt f L ∈ 𝓝 (c.base k x) :=
    (c.continuous_project k).continuousAt (mem_interior_iff_mem_nhds.mp hx)
  refine mem_of_superset hk ?_
  intro z hz
  rcases c.zero_or_positive k z with he|hp
  · exact he.symm ▸ (base_open c k _).mpr hz
  exact interior_subset (positive_robust hl hp)

end Relative

end
end StructureCompetition.Intrinsic
