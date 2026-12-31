import SweepPathSheets
import StructureCompetition.StableCore.CoreEquivalence

namespace SweepPath
open Set Filter Topology StructureCompetition

variable {J Y : Type*} [TopologicalSpace Y]

theorem no_open_atom [T1Space Y] [PreconnectedSpace Y] [Nontrivial Y]
    (x : Y) : Dense ({x}ᶜ : Set Y) := by
  apply dense_compl_singleton_iff_not_open.mpr
  intro h
  have hc : IsClopen ({x} : Set Y) := ⟨isClosed_singleton,h⟩
  obtain ⟨y,hy⟩ := exists_ne x
  exact hy (show y ∈ ({x} : Set Y) from by rw [hc.eq_univ (singleton_nonempty _)]; trivial)

variable [T1Space Y] [BaireSpace Y] [PreconnectedSpace Y] [Nontrivial Y] [Countable J]

theorem holes (a : J → unitInterval → Y) : Dense (actual a)ᶜ := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨⟨t,y⟩,h⟩
  let g : Y → unitInterval × Y := fun z => (t,z)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hd : Dense (⋂ j, ({a j t}ᶜ : Set Y)) :=
    dense_iInter_of_isOpen (fun j => isOpen_compl_singleton) (fun j => no_open_atom _)
  obtain ⟨z,hz,hn⟩ := (dense_iff_inter_open.mp hd) (g ⁻¹' U) (hU.preimage hg) ⟨y,h⟩
  refine ⟨g z,hz,?_⟩
  rintro ⟨j,hj⟩
  exact mem_iInter.mp hn j hj

omit [T1Space Y] [BaireSpace Y] [PreconnectedSpace Y] [Nontrivial Y] [Countable J] in
theorem no_open_at {D : Type*} [TopologicalSpace D] {f : D → Y}
    (hd : Dense (range f)) (hc : Dense (range f)ᶜ) :
    openLocus f = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have h : f '' univ ∈ 𝓝[closure (range f)] f x := hx univ (univ_mem)
  rw [image_univ,hd.closure_eq,nhdsWithin_univ] at h
  obtain ⟨z,hz,hz'⟩ := hc.inter_nhds_nonempty h
  exact hz hz'

theorem every_model [Infinite J] (a : J → unitInterval → Y) (h : Sweeps a)
    {D : Type*} [TopologicalSpace D] (f : D → unitInterval × Y)
    (full : range f = actual a) :
    openLocus f = ∅ ∧ stableCore f = ∅ ∧ robustLocus f = ∅ := by
  have ho := no_open_at (f:=f) (full.symm ▸ dense_graph a h) (full.symm ▸ holes a)
  have he := Set.eq_empty_of_subset_empty ((stableCore_subset_openLocus f).trans ho.subset)
  exact ⟨ho,he,Set.eq_empty_of_subset_empty ((robustLocus_subset_stableCore f).trans he.subset)⟩

end SweepPath
