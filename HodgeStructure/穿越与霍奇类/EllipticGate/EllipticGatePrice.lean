import EllipticGateScore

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
variable [TopologicalSpace B] (hc : closedHits m)
include hc

theorem every_price (D : Type) [TopologicalSpace D]
    (q : D → Pts (response s π m)) (hq : Continuous q) (hs : Function.Surjective q) :
    (Nonempty (ConnectedComponents (robustLocus (out (response s π m) ∘ q))) →
      radius (min j (Fintype.card I)) ≤ W_R (out (response s π m) ∘ q) (rowSphere I F) j) ∧
    (Nonempty (ConnectedComponents (stableCore (out (response s π m) ∘ q))) →
      radius (min j (Fintype.card I)) ≤ W_M (out (response s π m) ∘ q) (rowSphere I F) j) := by
  have : Nonempty B := ⟨(ho.enough (Classical.arbitrary I)).choose⟩
  have h := (inevitable s π m hc sphere_compact
    (sphere_ne u hu) hj).2.2 D q hq hs
  rwa [score_formula s π hg u hu hj m ho] at h

omit hg hu hj ho hc [Nonempty I] in
theorem strict_delta (lt : j < Fintype.card I) (jp : 0 < j) :
    radius (Fintype.card I) < radius (min j (Fintype.card I)) := by
  rw [min_eq_left lt.le]
  apply Real.sqrt_lt_sqrt (by positivity)
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast lt)

end EllipticGate
