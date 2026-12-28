import ChamberRootList
import ChamberSpace
namespace Chapter10.WeakJacobian.Paper.Pert
open Matrix Filter Topology
open Perturbed.Five StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
/-- One simultaneous weak neighbourhood, the real original seven-root list,
five imply seven, and equality of the actual three-product space for fixed Y. -/
theorem actual_chamber_model : ∃ (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ) (U : Set Raw45),
    StrictMono f ∧ (∀ i, Example.R true (f i)=0) ∧
    (∀ i, StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i)) ∧
    (∀ i, AnalyticAt ℝ (u i) baseR) ∧ U ∈ 𝓝 baseR ∧
    (∀ x ∈ U, ∀ t : Option ℝ, t ∈ (rawData x).positions ↔
      ∃ i, t=some (u i x) ∧ movingNormal (u i) x=0) ∧
    (∀ x ∈ U, ∀ v : Fin 5 → Fin 7, StrictMono v →
      (∀ i : Fin 5, movingNormal (u (v i)) x=0) → ∀ i : Fin 7, movingNormal (u i) x=0) ∧
    (∀ x ∈ U, ∀ y ∈ U, (rawData x).ordinary=(rawData y).ordinary →
      ((rawData x).P.U=(rawData y).P.U ↔ x=y)) := by
  obtain ⟨f,hfm,hfr,hfb⟩ := exist_all_roots
  choose u hua hub using fun i => real_root_branch (f i) (hfr i)
  obtain ⟨V,hV,hVinj⟩ := local_space_injective
  have hl := complete_mark_list f hfm hfr u hub
  have hfive (v : Fin 5 → Fin 7) :
      ∀ᶠ x in 𝓝 baseR, StrictMono v → (∀ i : Fin 5, movingNormal (u (v i)) x=0) →
        ∀ i : Fin 7, movingNormal (u i) x=0 := by
    by_cases hv : StrictMono v
    · filter_upwards [five_zeros_eventually f hfb hfr u hua (fun i => (hub i).start) v hv] with x hx _
      exact hx
    · simp [hv]
  let U : Set Raw45 := {x | x ∈ V ∧
    (∀ t : Option ℝ, t ∈ (rawData x).positions ↔ ∃ i, t=some (u i x) ∧ movingNormal (u i) x=0) ∧
    (∀ v : Fin 5 → Fin 7, StrictMono v → (∀ i : Fin 5, movingNormal (u (v i)) x=0) →
        ∀ i : Fin 7, movingNormal (u i) x=0)}
  have hU : U ∈ 𝓝 baseR := (show ∀ᶠ x in 𝓝 baseR, x ∈ V from hV).and
    (hl.and (eventually_all.mpr hfive))
  refine ⟨f,u,U,hfm,hfr,hub,hua,hU,?_,?_,?_⟩
  · intro x hx
    exact hx.2.1
  · intro x hx
    exact hx.2.2
  · intro x hx y hy
    exact hVinj x hx.1 y hy.1

#print axioms actual_chamber_model
end
end Chapter10.WeakJacobian.Paper.Pert
