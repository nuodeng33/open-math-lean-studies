import EllipticGatePrice

open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I F : Type} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {H : Type} [AddCommGroup H] [Module ℂ H]
  (s : System ℂ H I) (π : H →ₗ[ℂ] Block I F)


variable [FiniteDimensional ℂ F] [Nonempty I]

variable (hg : row_match s π) (u : F) (hu : ‖u‖ = 1) {j : ℕ} (hj : 1 ≤ j)
include hg hu hj


theorem covector_base :
    W_M (out (response s π hits)) (rowSphere I F) j = radius (min j (Fintype.card I)) :=
  (base_scores s π hg u hu hj hits hyper_omits hyper_closed).2

variable {B : Type} (m : B → Set I) (ho : Omits m)
include ho
variable [TopologicalSpace B] (hc : closedHits m)
include hc

/-- Keep the one-column systems and the hyperplane parameter.
The inputs are the identification on both columns and the individual
row images, not any assumptions on the joint menus or the strata. -/
theorem joint_price (hker : ∀ i, full s i = LinearMap.ker π ⊓ joint s Set.univ)
    (D : Type) [TopologicalSpace D] (q : D → Pts (response s π m))
    (hq : Continuous q) (hs : Function.Surjective q) (lt : j < Fintype.card I) :
    (∀ i l, i ≠ l → reading s i ⊓ reading s l = LinearMap.ker π ⊓ joint s Set.univ) ∧
    (Function.Injective (output s π)) ∧
    (stableCore (out (response s π m)) = robustLocus (out (response s π m))) ∧
    (W_M (out (response s π m)) (rowSphere I F) (Fintype.card I) = radius (Fintype.card I)) ∧
    (W_R (out (response s π m)) (rowSphere I F) j = radius j) ∧
    (Nonempty (ConnectedComponents (robustLocus (out (response s π m) ∘ q))) →
      radius (Fintype.card I) < W_R (out (response s π m) ∘ q) (rowSphere I F) j) ∧
    (Nonempty (ConnectedComponents (stableCore (out (response s π m) ∘ q))) →
      radius (Fintype.card I) < W_M (out (response s π m) ∘ q) (rowSphere I F) j) := by

  have ha := survives s π hg u hu
  have hh := every_price s π hg u hu hj m ho hc D q hq hs
  have he := strict_delta lt hj
  refine ⟨fun _ _ h => two s _ hker h,
    faithfulness s π hker ha, same_loci s π m hc (always_extend m ho) hker ha,
    ?_,?_,fun hn => lt_of_lt_of_le he (hh.1 hn),fun hn => lt_of_lt_of_le he (hh.2 hn)⟩
  · simpa only [min_self] using (base_scores s π hg u hu (hj.trans lt.le) m ho hc).2
  · simpa only [min_eq_left lt.le] using (base_scores s π hg u hu hj m ho hc).1

end EllipticGate
