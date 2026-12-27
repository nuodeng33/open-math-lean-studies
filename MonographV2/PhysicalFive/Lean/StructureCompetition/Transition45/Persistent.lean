module

public import StructureCompetition.Transition45.JointRegion

/-! Every chamber has a dense open set with the predicted shape count, both jointly and on every nearby slice. -/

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

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem SignedNeighborhood.full_count [CompleteSpace P]
    (h : SignedNeighborhood W S p x r (Window U F G m k W b))
    (hw : Witnessed r S b m k p) (σ : Signs) :
    (∀ a ∈ jointRegion S p r σ, (validFiber U F G a).ncard = bits σ) ∧
    ∃ D ⊆ jointRegion S p r σ, IsOpen D ∧ jointRegion S p r σ ⊆ closure D ∧
      ∀ a ∈ D, Counted U F G m k σ a := by
  obtain ⟨ho,hc,_,all⟩ := h.joint σ
  have hz (z) (he : z ∈ jointRegion S p r σ) : Zone U F G m k b σ z :=
    (all _ he).1.2 σ (all _ he).2
  obtain ⟨a,ha,good⟩ := hw σ
  have hmem := slice_subset (mem_ball_self h.positive : p ∈ ball p r) ha
  exact ⟨fun _ h => (hz _ h).count,Zone.generic (φ := id) ho hc.isPreconnected
    (fun _ _ => analyticAt_id) hz ⟨(p,a),hmem,good⟩⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem SignedNeighborhood.every_slice
    (h : SignedNeighborhood W S p x r (Window U F G m k W b))
    (hw : Witnessed r S b m k p) :
    ∀ᶠ q in 𝓝 p, W (cross S q) = 0 ∧
      (∀ i, b (ordinary i) () (cross S q) ∈ validFiber U F G (cross S q)) ∧
      ∀ σ, IsOpen (region S q r σ) ∧ IsConnected (region S q r σ) ∧
        S (q,0) ∈ closure (region S q r σ) ∧
        (∀ a ∈ region S q r σ, (validFiber U F G (q,a)).ncard = bits σ) ∧
        ∃ D ⊆ region S q r σ, IsOpen D ∧ region S q r σ ⊆ closure D ∧
          ∀ a ∈ D, Counted U F G m k σ (q,a) := by
  filter_upwards [h.witness hw,Metric.ball_mem_nhds p h.positive] with q witness hq
  obtain ⟨eq,reg⟩ := h.across hq
  refine ⟨eq,reg,?_⟩
  intro σ
  obtain ⟨op,conn,adj,_⟩ := h.incident hq σ
  exact ⟨op,conn,adj,h.slice hq witness σ⟩

end
end StructureCompetition.Transition45
