module

public import StructureCompetition.Transition45.Arrangement

/-! Conditional local transition theorem with analytic walls, joint and sliced generic counts and a uniform parameter neighborhood. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

open Asymptotics Metric
variable {X Y M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : Source X → Y} {G : Set (Source X)} {D : Source X → ℝ}
    {p : Along} {x : Shape} {y : Site → X} {W S : Params → Shape}
    {b : Family X} {u : Site → Set X} {m : Source X → M} {k : Source X → ℝ} {r : ℝ}


omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] in
theorem SignedNeighborhood.simultaneous {U : Set X}
    (h : SignedNeighborhood W S (0,p) x r (Window U F G m k W b))
    (hw : Witnessed r S b m k (0,p)) :
    ∀ᶠ τ in 𝓝 (0:ℝ), W (common S p τ) = 0 ∧
      (∀ i, b (ordinary i) () (common S p τ) ∈ validFiber U F G (common S p τ)) ∧
      distinguishes W S p r τ ∧ ∀ σ, allRegions U F G m k S p r τ σ := by
  have ht : Tendsto (fun τ => (τ,p)) (𝓝 (0:ℝ)) (𝓝 (0,p)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ball_mem_nhds (0:ℝ) h.positive,ht.eventually (h.witness hw),
    ht.eventually (h.every_slice hw)] with τ hτ seen all
  refine ⟨all.1,all.2.1,h.distinct_regions hτ,?_⟩
  intro σ
  obtain ⟨op,conn,adj,_⟩ := h.halls hτ σ
  obtain ⟨count,den⟩ := h.table_slice hτ seen σ
  exact ⟨op,conn,adj,count,den,all.2.2 σ⟩

theorem simultaneous_transitions (h : SevenData F G D ((0,p),x) y W b)
    (rank : Regular W ((0,p),x)) (flat : fderiv ℝ W ((0,p),x) ((1,0),0) = 0)
    (hm : ∀ z, AnalyticAt ℝ m z) (hk : ∀ z, AnalyticAt ℝ k z)
    (hw : NearWitness (0,p) x W b m k)
    {A : Site → Set X} (ha : ∀ i, A i ∈ 𝓝 (y i)) :
    ∃ (u : Site → Set X) (S : Params → Shape) (r : ℝ),
      (∀ i, IsOpen (u i) ∧ y i ∈ u i ∧ u i ⊆ A i) ∧
      (∀ i j, i ≠ j → Disjoint (u i) (u j)) ∧
      SignedNeighborhood W S (0,p) x r (Window (⋃ i, u i) F G m k W b) ∧
      AnalyticAt ℝ (path S p) 0 ∧
      ((fun τ => path S p τ-x) =O[𝓝 (0:ℝ)] (fun τ => τ^2)) ∧
      ∀ᶠ τ in 𝓝 (0:ℝ), W (common S p τ) = 0 ∧
        (∀ i, b (ordinary i) () (common S p τ) ∈ validFiber (⋃ i, u i) F G (common S p τ)) ∧
        distinguishes W S p r τ ∧ ∀ σ, allRegions (⋃ i, u i) F G m k S p r τ σ := by
  obtain ⟨u,S,r,op,sep,ok⟩ := h.window rank hm hk ha
  exact ⟨u,S,r,op,sep,ok,ok.path_analytic,ok.displacement flat,ok.simultaneous (ok.seed hw)⟩

end
end StructureCompetition.Transition45
