import EllipticGateGraph
open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I H T B : Type} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  (s : System ℂ H I) (π : H →ₗ[ℂ] T) (m : B → Set I)

variable [TopologicalSpace B] [Finite I] [FiniteDimensional ℂ T]

theorem stable_iff (hc : closedHits m) (he : extensions m)
    (hker : ∀ i, full s i = LinearMap.ker π ⊓ joint s Set.univ)
    (hread : ∀ i, ∃ x ∈ reading s i, π x ≠ 0)
    (p : Pts (response s π m)) :
    p ∈ stableCore (out (response s π m)) ↔ decisive s π m p :=
  ⟨fun h => unique_open s π m hc he hker hread (stableCore_subset_openLocus _ h),
    fun h => robustLocus_subset_stableCore _ (decisive_robust s π m h)⟩

theorem same_loci (hc : closedHits m) (he : extensions m)
    (hker : ∀ i, full s i = LinearMap.ker π ⊓ joint s Set.univ)
    (hread : ∀ i, ∃ x ∈ reading s i, π x ≠ 0) :
    stableCore (out (response s π m)) = robustLocus (out (response s π m)) :=
  Set.ext fun p => (stable_iff s π m hc he hker hread p).trans
    (robust_iff s π m hc he hker hread p).symm

theorem nonempty_core [Nonempty B] :
    Nonempty (ConnectedComponents (stableCore (out (response s π m)))) := by
  obtain ⟨_,hc,hs,-⟩ :=
    realize (response s π m) (finite_response s π m) (Classical.arbitrary B)
  obtain ⟨x,hx⟩ := hc.nonempty
  exact ⟨ConnectedComponents.mk
    (⟨x,robustLocus_subset_stableCore _ (hs hx)⟩ : stableCore (out (response s π m)))⟩

end EllipticGate
