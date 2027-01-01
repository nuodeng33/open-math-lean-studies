import EllipticGateForm

open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I F : Type} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {H : Type} [AddCommGroup H] [Module ℂ H]
  (s : System ℂ H I) (π : H →ₗ[ℂ] Block I F)


variable [FiniteDimensional ℂ F] [Nonempty I]

variable (hg : row_match s π) (u : F) (hu : ‖u‖ = 1) {j : ℕ} (hj : 1 ≤ j)
include hg hu hj

variable {B : Type} (m : B → Set I) (ho : Omits m)
include ho

theorem score_formula :
    W (rows (response s π m)) (rowSphere I F) j = radius (min j (Fintype.card I)) := by
  rw [all_menus s π m ho sphere_compact (sphere_ne u hu) hj,equal_menus s π hg]
  exact sharp u hu hj

variable [TopologicalSpace B] (hc : closedHits m)
include hc

theorem base_scores :
    W_R (out (response s π m)) (rowSphere I F) j = radius (min j (Fintype.card I)) ∧
    W_M (out (response s π m)) (rowSphere I F) j = radius (min j (Fintype.card I)) := by
  have : Nonempty B := ⟨(ho.enough (Classical.arbitrary I)).choose⟩
  have h := inevitable s π m hc sphere_compact (sphere_ne u hu) hj
  rw [score_formula s π hg u hu hj m ho] at h
  exact ⟨h.1,h.2.1⟩

end EllipticGate
