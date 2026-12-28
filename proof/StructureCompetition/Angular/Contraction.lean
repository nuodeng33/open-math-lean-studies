module

public import StructureCompetition.Angular.Vertex
public import Mathlib.Topology.Homotopy.Contractible

/-! The entire stable restriction contracts to the vertex and forms one component there. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {P F : Type*} [TopologicalSpace P]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {d : ℕ} {C : Cone P} {f : P → F} {x : P} {y : F} {t : ℝ}

theorem Homogeneous.into_stable (h : Homogeneous C d f) (hv : C.vertex∈stableCore f)
    (ht : 0≤t) (hx : x∈stableCore f) : C.radius t x∈stableCore f := by
  rcases ht.eq_or_lt with rfl|ht
  · rwa [C.zero]
  exact h.stable_scale ht hx

theorem Homogeneous.contract (h : Homogeneous C d f) (hv : C.vertex∈stableCore f) :
    ContractibleSpace (stableCore f) := by
  let H (u : unitInterval × stableCore f) : stableCore f :=
    ⟨C.radius (1-u.1.val) u.2.val,h.into_stable hv (sub_nonneg.mpr u.1.property.2) u.2.property⟩
  have hc : Continuous H := by
    apply Continuous.subtype_mk
    exact C.continuous.comp
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).prodMk
        (continuous_subtypeVal.comp continuous_snd))
  refine (contractible_iff_id_nullhomotopic _).mpr
    ⟨⟨_,hv⟩,⟨⟨⟨H,hc⟩,fun x => ?_,fun x => ?_⟩⟩⟩
  · exact Subtype.ext (by change C.radius (1-0) x.val=x.val;rw [sub_zero,C.one])
  exact Subtype.ext (by change C.radius (1-1) x.val=C.vertex;rw [sub_self,C.zero])

theorem Homogeneous.one_component (h : Homogeneous C d f) (hv : C.vertex∈stableCore f) :
    ∃ c, stableComponentSet f c=stableCore f ∧
      f '' stableComponentSet f c=closure (range f) := by
  have := h.contract hv
  have hc : IsConnected (stableCore f) := isConnected_iff_connectedSpace.mpr inferInstance
  obtain ⟨c,hc,_⟩ := connected_subset_stableCore_subset_component f hc Subset.rfl
  have he := Set.Subset.antisymm (stableComponentSet_subset_stableCore f c) hc
  exact ⟨c,he,by rw [he,h.covers hv]⟩

end
end StructureCompetition.Angular
