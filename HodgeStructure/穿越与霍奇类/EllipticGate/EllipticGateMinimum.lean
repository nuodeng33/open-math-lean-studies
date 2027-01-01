import EllipticGateCore
open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I H T B : Type} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  (s : System ℂ H I) (π : H →ₗ[ℂ] T) (m : B → Set I)

variable [TopologicalSpace B] [Finite I] [FiniteDimensional ℂ T]

variable [Nonempty B] (hc : closedHits m)
    {Y : Set T} (hY : IsCompact Y) (hne : Y.Nonempty) {j : ℕ} (hj : 1 ≤ j)
include hc hY hne hj

theorem inevitable :
    W_R (out (response s π m)) Y j = W (rows (response s π m)) Y j ∧
    W_M (out (response s π m)) Y j = W (rows (response s π m)) Y j ∧
    ∀ (D : Type) [TopologicalSpace D] (q : D → Pts (response s π m)),
      Continuous q → Function.Surjective q →
      (Nonempty (ConnectedComponents (robustLocus (out (response s π m) ∘ q))) →
         W (rows (response s π m)) Y j ≤ W_R (out (response s π m) ∘ q) Y j) ∧
      (Nonempty (ConnectedComponents (stableCore (out (response s π m) ∘ q))) →
         W (rows (response s π m)) Y j ≤ W_M (out (response s π m) ∘ q) Y j) := by
  have hu := upper_response s π m hc
  have hf := finite_response s π m
  have hm := stable_score _ hu hf hY hne hj
  refine ⟨robust_score _ hu hf hY hne hj,hm,?_⟩
  have := nonempty_core s π m
  obtain ⟨lr,lm,-⟩ := theorem1_simultaneous_minimum (out (response s π m))
  intro D _ q hq hs
  rw [← hm]
  constructor
  · intro hn
    exact lr D q hq hs hY hne j hj
  · intro hn
    exact lm D q hq hs hY hne j hj

end EllipticGate
