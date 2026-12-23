module

public import StructureCompetition.Intrinsic.Labels

/-! One exponent works for connected components of every intermediate height set. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Contact
open RealProjection SemiGeometry
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} {c : HeightRule E ι} {S : Set E} {k : ℕ}

variable [Finite ι]

theorem descends_eventually (h : Definable c) :
    ∃ N : ℕ, 0 < N ∧ ∀ k ≥ N, Descends c k := by
  obtain ⟨C,hC,eq,all⟩ := finite_path_cover (S := layer c 1) (layer_semi h 1)
  let := hC.to_subtype
  have sub (a : ↥C) : a.val ⊆ layer c 1 :=
    eq ▸ Set.subset_sUnion_of_mem a.property
  have cover (x : E) (hx : x ∈ c.domain) : ∃ a : ↥C, x ∈ Prod.fst '' a.val := by
    have hit := (layer_image (c := c) one_pos).symm.subset hx
    obtain ⟨z,hz,rfl⟩ := hit
    obtain ⟨A,hA,hz'⟩ := mem_sUnion.mp (eq.symm.subset hz)
    exact ⟨⟨A,hA⟩,z,hz',rfl⟩
  have small (a : ↥C) : Prod.fst '' a.val ⊆ c.domain :=
    (image_mono (sub a)).trans (layer_image one_pos).subset
  obtain ⟨N,hN,reach⟩ := family_power h (fun a : ↥C => Prod.fst '' a.val)
    (fun a => (all _ a.property).1.project_fst) small
  exact ⟨N,hN,fun k le => label_descent (hN.trans_le le) (fun a : ↥C => a.val)
    cover (fun a => (sub a).trans (layer_mono (hN.trans_le le)))
    (fun a => (all _ a.property).2.isConnected.isPreconnected) (reach k le)⟩

end Contact

end
end StructureCompetition.Intrinsic
