module

public import StructureCompetition.SemiGeometry.Realization

/-! The true simultaneous minima over continuous semialgebraic presentations. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {P : Type u} [TopologicalSpace P] {e : P → E} {f : P → F}

def robustCosts (e : P → E) (f : P → F) (K : Set F) (j : ℕ) : Set ℝ :=
  {r | ∃ (Q : Type u) (_ : TopologicalSpace Q) (q : Q → P),
    Presents e q ∧ W_R (f ∘ q) K j = r}

def stableCosts (e : P → E) (f : P → F) (K : Set F) (j : ℕ) : Set ℝ :=
  {r | ∃ (Q : Type u) (_ : TopologicalSpace Q) (q : Q → P),
    Presents e q ∧ W_M (f ∘ q) K j = r}

variable [Nonempty P] (he : IsEmbedding e) (hf : Continuous f)
variable (h : Semi (fun z => z ∈ Diagram e f)) {K : Set F} {j : ℕ}
include he hf h

theorem least_errors (hk : IsCompact K) (hn : K.Nonempty) (hj : 1 ≤ j) :
    IsLeast (robustCosts e f K j) (W_M f K j) ∧ IsLeast (stableCosts e f K j) (W_M f K j) := by
  let _ := stable_nonempty he hf h
  have hu := universal_attains f hk hn
  have hp := universal_presents he h
  refine ⟨⟨⟨universalSpace f,inferInstance,universalProj f,hp,hu.1 j hj⟩,?_⟩,
    ⟨⟨universalSpace f,inferInstance,universalProj f,hp,hu.2.1 j hj⟩,?_⟩⟩
  · rintro _ ⟨Q,hQ,q,hq,rfl⟩
    exact (presentation_lower he h hf hq hk hn hj).1
  rintro _ ⟨Q,hQ,q,hq,rfl⟩
  exact (presentation_lower he h hf hq hk hn hj).2

theorem strict_iff (hk : IsCompact K) (hn : K.Nonempty) (hj : 1 ≤ j) :
    (∀ (Q : Type u) [TopologicalSpace Q] (q : Q → P), Presents e q →
      W_inf_R (f ∘ q) K < W_R (f ∘ q) K j) ↔ W_inf_target f K < W_M f K j := by
  constructor
  · intro hq
    let _ := stable_nonempty he hf h
    have hp := universal_presents he h
    have ht := hq _ _ hp
    rwa [(presentation_adaptive he h hf hp K).1,(universal_attains f hk hn).1 j hj] at ht
  intro ht Q _ q hp
  rw [(presentation_adaptive he h hf hp K).1]
  exact ht.trans_le (presentation_lower he h hf hp hk hn hj).1

theorem simultaneous_minimum :
    Presents e (universalProj f) ∧
      (∀ p, IsConnected (universalProj f ⁻¹' {p})) ∧
      (Continuous (universalSection f) ∧ universalProj f ∘ universalSection f = id) ∧
      ∀ K : Set F, IsCompact K → K.Nonempty → ∀ j : ℕ, 1 ≤ j →
        W_R (f ∘ universalProj f) K j = W_M f K j ∧
        W_M (f ∘ universalProj f) K j = W_M f K j ∧
        IsLeast (robustCosts e f K j) (W_M f K j) ∧
        IsLeast (stableCosts e f K j) (W_M f K j) := by
  let _ := stable_nonempty he hf h
  refine ⟨universal_presents he h,isConnected_universalProj_fiber f,
    ⟨continuous_universalSection f,universalProj_comp_section f⟩,?_⟩
  intro K hk hn j hj
  have hu := universal_attains f hk hn
  exact ⟨hu.1 j hj,hu.2.1 j hj,least_errors he hf h hk hn hj⟩

end

end StructureCompetition.SemiGeometry
