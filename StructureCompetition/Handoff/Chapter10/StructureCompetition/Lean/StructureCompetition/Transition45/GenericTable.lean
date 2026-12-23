module

public import StructureCompetition.Transition45.Halls

/-! For each nearby table the generic conclusion holds in all ordinary directions and in the prescribed four directions. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : B} {q r : ℝ} {x : Shape} {W S : (ℝ × B) × Shape → Shape}
    {V : Set ((ℝ × B) × Shape)} {σ : Signs}
open Metric
variable {X Y M : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : ((ℝ × B) × Shape) × X → Y} {G : Set (((ℝ × B) × Shape) × X)}
    {b : ∀ i, Tag i → (ℝ × B) × Shape → X} {U : Set X}
    {m : ((ℝ × B) × Shape) × X → M} {k : ((ℝ × B) × Shape) × X → ℝ}

theorem SignedNeighborhood.table_slice [CompleteSpace B]
    (h : SignedNeighborhood W S (0,p) x r (Window U F G m k W b))
    (hq : q ∈ ball (0:ℝ) r) (hw : Witnessed r S b m k (q,p)) (σ : Signs) :
    (∀ a ∈ hall S p r q σ, (validFiber U F G (place q a)).ncard = bits σ) ∧
    ∃ D ⊆ hall S p r q σ, IsOpen D ∧ hall S p r q σ ⊆ closure D ∧
      ∀ a ∈ D, Counted U F G m k σ (place q a) := by
  obtain ⟨ho,hc,_,all⟩ := h.halls hq σ
  have hz (z) (he : z ∈ hall S p r q σ) : Zone U F G m k b σ (place q z) :=
    (all _ he).1.2 σ (all _ he).2
  obtain ⟨a,ha,good⟩ := hw σ
  have hmem := hall_contains hq ha
  exact ⟨fun _ h => (hz _ h).count,Zone.generic (φ := place q) ho hc.isPreconnected
    (fun _ _ => place_analytic _ _) hz ⟨(p,a),hmem,good⟩⟩

theorem SignedNeighborhood.tables [CompleteSpace B]
    (h : SignedNeighborhood W S (0,p) x r (Window U F G m k W b))
    (hw : Witnessed r S b m k (0,p)) :
    ∀ᶠ q in 𝓝 (0:ℝ), W (cross S (q,p)) = 0 ∧
      ∀ σ, IsOpen (hall S p r q σ) ∧ IsConnected (hall S p r q σ) ∧
        (p,S ((q,p),0)) ∈ closure (hall S p r q σ) ∧
        (∃ D ⊆ hall S p r q σ, IsOpen D ∧ hall S p r q σ ⊆ closure D ∧
          ∀ a ∈ D, Counted U F G m k σ (place q a)) ∧
        ∃ E ⊆ region S (q,p) r σ, IsOpen E ∧ region S (q,p) r σ ⊆ closure E ∧
          ∀ a ∈ E, Counted U F G m k σ ((q,p),a) := by
  have ht : Tendsto (fun q => (q,p)) (𝓝 (0:ℝ)) (𝓝 (0,p)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [Metric.ball_mem_nhds 0 h.positive,ht.eventually (h.witness hw),
    ht.eventually (h.every_slice hw)] with q hq hq' all
  refine ⟨all.1,?_⟩
  intro σ
  obtain ⟨op,conn,adj,_⟩ := h.halls hq σ
  exact ⟨op,conn,adj,(h.table_slice hq hq' σ).2,(all.2.2 σ).2.2.2.2⟩

end
end StructureCompetition.Transition45
