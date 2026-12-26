module
public import StructureCompetition.OpenLocus

/-! Chapter 8: density of *actual* robust outputs after retaining a matrix parameter.
No assertion that the presentation is open at every point or has dense robust inputs. -/
@[expose] public section

namespace StructureCompetition.ChapterEight
open Set Filter Topology
variable {P Q Y : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]

/-- A surjective change of parameters may fail to be open everywhere. Nevertheless, where both
maps are robustly open their composite is robustly open. -/
theorem robust_comp_on (f : P → Y) (q : Q → P) (hq : Continuous q)
    (hs : Function.Surjective q) :
    robustLocus q ∩ q ⁻¹' robustLocus f ⊆ robustLocus (f ∘ q) := by
  apply interior_maximal _ ((isOpen_robustLocus q).inter ((isOpen_robustLocus f).preimage hq))
  rintro p ⟨hp,hfp⟩ U hU
  have hqU := (robustLocus_subset_openLocus q hp) U hU
  rw [hs.range_eq, closure_univ, nhdsWithin_univ] at hqU
  have hr : range (f ∘ q) = range f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨q x,rfl⟩
    · rintro ⟨x,rfl⟩; obtain ⟨w,rfl⟩ := hs x; exact ⟨w,rfl⟩
  rw [hr]
  change (fun x => f (q x)) '' U ∈ 𝓝[closure (range f)] f (q p)
  rw [← Set.image_image f q U]
  exact (robustLocus_subset_openLocus f hfp) _ hqU

/-- Dense *images* of the two robust loci suffice. In particular no density assumption on
the robust locus inside the possibly singular parameter space Q is made. -/
theorem dense_robust_comp (f : P → Y) (q : Q → P) (hf : Continuous f)
    (hq : Continuous q) (hs : Function.Surjective q)
    (hR : Dense (q '' robustLocus q))
    (hF : closure (f '' robustLocus f) = closure (range f)) :
    closure ((f ∘ q) '' robustLocus (f ∘ q)) = closure (range f) := by
  apply Set.Subset.antisymm
  · apply closure_mono
    rintro _ ⟨x,_,rfl⟩
    exact ⟨q x,rfl⟩
  · rw [← hF]
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closure_iff]
    intro U hU hfx
    let V := robustLocus f ∩ f ⁻¹' U
    have hVo : IsOpen V := (isOpen_robustLocus f).inter (hU.preimage hf)
    have hVx : x ∈ V := ⟨hx,hfx⟩
    obtain ⟨_,⟨hV,⟨u,hu,rfl⟩⟩⟩ := hR.inter_open_nonempty V hVo ⟨x,hVx⟩
    exact ⟨f (q u),hV.2,u,robust_comp_on f q hq hs ⟨hu,hV.1⟩,rfl⟩

end StructureCompetition.ChapterEight

