module

public import StructureCompetition.Transition45.GenericTable

/-! Witnesses arbitrarily close on the fixed slice suffice. The common zero is locally unique in those four coordinates. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {x : Shape} {W S : P × Shape → Shape}
open Metric
variable {q : P} {V : Set (P × Shape)} {r : ℝ} {σ : Signs}
variable {X Y M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : (P × Shape) × X → Y} {G : Set ((P × Shape) × X)} {D : (P × Shape) × X → ℝ}
    {b : ∀ i, Tag i → P × Shape → X} {y : Site → X} {U : Set X}
    {m : (P × Shape) × X → M} {k : (P × Shape) × X → ℝ}

def NearWitness (p : P) (x : Shape) (W : P × Shape → Shape)
    (b : ∀ i, Tag i → P × Shape → X) (m : (P × Shape) × X → M) (k : (P × Shape) × X → ℝ) :=
  ∀ σ, ∃ᶠ a in 𝓝 x, chamber σ (W (p,a)) ∧ Simple σ b m k (p,a)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup M] [NormedSpace ℝ M] in
theorem SignedNeighborhood.seed (h : SignedNeighborhood W S p x r V)
    (hw : NearWitness p x W b m k) : Witnessed r S b m k p := by
  intro σ
  have ht : Tendsto (fun a => (p,a)) (𝓝 x) (𝓝 (p,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hw' : Tendsto (fun a => W (p,a)) (𝓝 x) (𝓝 (0:Shape)) := by
    rw [←h.chart.image]
    exact h.chart.analytic.continuousAt.tendsto.comp ht
  have ht' := (ht.eventually h.chart.left).and (hw'.eventually (Metric.ball_mem_nhds 0 h.positive))
  obtain ⟨a,⟨side,ok⟩,back,small⟩ := ((hw σ).and_eventually ht').exists
  exact ⟨a,⟨W (p,a),⟨small,side⟩,back⟩,ok⟩

theorem SignedNeighborhood.unique_center (h : SignedNeighborhood W S p x r V) :
    ∃ U ∈ 𝓝 x, ∀ᶠ q in 𝓝 p, S (q,0) ∈ U ∧
      ∀ a ∈ U, W (q,a) = 0 ↔ a = S (q,0) := by
  have unique := h.unique
  rw [nhds_prod_eq] at unique
  obtain ⟨T,ht,U,hu,sub⟩ := mem_prod_iff.mp unique
  have ht' : Tendsto (fun q => (q,(0:Shape))) (𝓝 p) (𝓝 (p,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hs : Tendsto (fun q => S (q,0)) (𝓝 p) (𝓝 x) := by
    rw [←h.chart.start]
    exact h.chart.inverse.continuousAt.tendsto.comp ht'
  refine ⟨U,hu,?_⟩
  filter_upwards [ht,hs.eventually hu,ht'.eventually h.chart.right] with q hq here at_zero
  refine ⟨here,fun a ha => ⟨fun he => (sub (show (q,a) ∈ T ×ˢ U from ⟨hq,ha⟩) he).symm,?_⟩⟩
  rintro rfl
  exact at_zero

end
end StructureCompetition.Transition45
