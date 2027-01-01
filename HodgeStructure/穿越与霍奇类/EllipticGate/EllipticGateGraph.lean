import EllipticGateBranches
open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I H T B : Type} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  (s : System ℂ H I) (π : H →ₗ[ℂ] T) (m : B → Set I)

variable [TopologicalSpace B] [Finite I] [FiniteDimensional ℂ T]

theorem decisive_robust {p : Pts (response s π m)} (hp : decisive s π m p) :
    p ∈ robustLocus (out (response s π m)) := by
  apply clean_robust _ (finite_response s π m) (par _ p)
  refine ⟨⟨out _ p,in_row _ p⟩,?_,rfl⟩
  rw [clean_iff]
  rintro _ ⟨⟨c,rfl⟩,hne⟩ h
  apply hne
  change output s π (m c) = output s π (m (par _ p))
  rw [hp c h]

theorem robust_iff (hc : closedHits m) (he : extensions m)
    (hker : ∀ i, full s i = LinearMap.ker π ⊓ joint s Set.univ)
    (hread : ∀ i, ∃ x ∈ reading s i, π x ≠ 0)
    (p : Pts (response s π m)) :
    p ∈ robustLocus (out (response s π m)) ↔ decisive s π m p :=
  ⟨fun h => unique_open s π m hc he hker hread (robustLocus_subset_openLocus _ h),
    decisive_robust s π m⟩

end EllipticGate
