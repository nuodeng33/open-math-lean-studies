module

public import StructureCompetition.Angular.OpenRays

/-! The largest open restriction retains the origin exactly outside the zero-winding, one-turn threshold. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

theorem MapData.vertex_criterion (h : MapData d f φ ν) :
    (0:ℂ)∈stableCore f ↔ ¬AtThreshold φ ν := by
  have hg := h.form.homogeneous h.degree
  constructor
  · intro ho
    have he := hg.covers ho
    rw [h.onto.range_eq,closure_univ] at he
    exact h.directions_iff.mp (fun t => (h.hit_direction (ray_ne t) (directed_ray t)).mp
      (by rw [he];trivial))
  intro hn
  exact hg.of_nonzero fun z _ hz =>
    (h.hit_direction hz (show directed z z.arg from (ray_arg _).symm)).mpr (h.above hn _)

theorem MapData.core_with_vertex (h : MapData d f φ ν) (hn : ¬AtThreshold φ ν) :
    stableCore f=openLocus f ∧ ContractibleSpace (stableCore f) ∧ f '' stableCore f=univ := by
  have hv := h.vertex_criterion.mpr hn
  have hg := h.form.homogeneous h.degree
  refine ⟨Set.Subset.antisymm (stableCore_subset_openLocus _) ?_,hg.contract hv,?_⟩
  · intro z hz
    rcases eq_or_ne z 0 with rfl|hn
    · exact hv
    exact (h.off_vertex hn).1.mpr hz
  rw [hg.covers hv,h.onto.range_eq,closure_univ]

theorem MapData.core_without_vertex (h : MapData d f φ ν) (he : AtThreshold φ ν) :
    stableCore f=openLocus f \ {0} ∧ stableCore f=robustLocus f := by
  have hn : (0:ℂ)∉stableCore f := fun hv => h.vertex_criterion.mp hv he
  refine ⟨Set.Subset.antisymm ?_ ?_,Set.Subset.antisymm ?_ (robustLocus_subset_stableCore _)⟩
  · intro z hz
    exact ⟨stableCore_subset_openLocus _ hz,fun h => hn ((mem_singleton_iff.mp h) ▸ hz)⟩
  · intro z hz
    exact (h.off_vertex (fun eq => hz.2 eq)).1.mpr hz.1
  intro z hz
  exact h.regular_open (fun eq => hn (eq ▸ hz)) (stableCore_subset_openLocus _ hz)

open Classical in
theorem MapData.core_formula (h : MapData d f φ ν) :
    openLocus f=(excluded φ)ᶜ ∧
      stableCore f=if AtThreshold φ ν then (excluded φ)ᶜ \ {0} else (excluded φ)ᶜ := by
  refine ⟨h.open_locus,?_⟩
  split
  · rename_i he
    rw [(h.core_without_vertex he).1,h.open_locus]
  rename_i hn
  rw [(h.core_with_vertex hn).1,h.open_locus]

end
end StructureCompetition.Angular
