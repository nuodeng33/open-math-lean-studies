module

public import StructureCompetition.Transition45.Zone

/-! Analytic continuation of all shape and marker distinctions along any connected analytic family. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {p : P} {F : P × X → Y} {G : Set (P × X)} {D : P × X → ℝ}
    {y : Site → X} {W : P → Shape} {b : ∀ i, Tag i → P → X}
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {m : P × X → S} {k : P × X → ℝ} {σ : Signs} {U : Set X}

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {T : Set A} {φ : A → P}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem Zone.generic (ho : IsOpen T) (hc : IsPreconnected T)
    (ha : AnalyticOnNhd ℝ φ T) (hz : ∀ a ∈ T, Zone U F G m k b σ (φ a))
    (hw : ∃ a ∈ T, Simple σ b m k (φ a)) :
    ∃ V ⊆ T, IsOpen V ∧ T ⊆ closure V ∧ ∀ a ∈ V, Counted U F G m k σ (φ a) := by
  obtain ⟨a,ea,good⟩ := hw
  have h : Generic T (fun r => Simple σ b m k (φ r)) := by
    apply analytic_witness (m := fun i => observe σ b m i ∘ φ)
      (k := fun i => observe σ b k i ∘ φ) ho hc _ _ ea good
    · exact fun i z ez => ((hz _ ez).shapes i).comp (ha _ ez)
    exact fun i z ez => ((hz _ ez).tests i).comp (ha _ ez)
  obtain ⟨op,dense⟩ := h.open_dense ho
  exact ⟨{r ∈ T | Simple σ b m k (φ r)},fun _ h => h.1,op,dense,fun _ h => (hz _ h.1).good h.2⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ A] in
theorem Zone.persist {x : A} (ha : ContinuousAt φ x)
    (hz : Zone U F G m k b σ (φ x)) (good : Simple σ b m k (φ x)) :
    ∀ᶠ a in 𝓝 x, Simple σ b m k (φ a) :=
  ha.eventually (Sees.near (fun i => (hz.shapes i).continuousAt)
    (fun i => (hz.tests i).continuousAt) good)

end
end StructureCompetition.Transition45
