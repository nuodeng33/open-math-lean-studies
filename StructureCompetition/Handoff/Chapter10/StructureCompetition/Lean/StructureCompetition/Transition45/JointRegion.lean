module

public import StructureCompetition.Transition45.GraphOpen

/-! Open connected sign chambers in the full target and parameter space, with each four-dimensional slice inside. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {x : Shape} {W S : P × Shape → Shape}
open Metric
variable {q : P} {V : Set (P × Shape)} {r : ℝ} {σ : Signs}

def jointRegion (S : P × Shape → Shape) (p : P) (r : ℝ) (σ : Signs) :=
  graphMap S '' (ball p r ×ˢ sector σ r)

omit [NormedSpace ℝ P] in
theorem slice_subset {a : Shape} (hq : q ∈ ball p r) (ha : a ∈ region S q r σ) :
    (q,a) ∈ jointRegion S p r σ := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨(q,u),⟨hq,hu⟩,rfl⟩

theorem SignedNeighborhood.joint [CompleteSpace P] (h : SignedNeighborhood W S p x r V)
    (σ : Signs) :
    IsOpen (jointRegion S p r σ) ∧ IsConnected (jointRegion S p r σ) ∧
    (p,x) ∈ closure (jointRegion S p r σ) ∧
    ∀ a ∈ jointRegion S p r σ, a ∈ V ∧ chamber σ (W a) := by
  let B := ball p r ×ˢ sector σ r
  have hs : B ⊆ ball (p,(0:Shape)) r := fun _ hz => pair_in hz.1 hz.2.1
  have center : p ∈ ball p r := mem_ball_self h.positive
  have ho : IsOpen B := isOpen_ball.prod (sector_open _ _)
  have an : AnalyticOnNhd ℝ S B := fun z hz => h.analytic _ (hs hz)
  have hc : ContinuousOn (graphMap S) B :=
    continuous_fst.continuousOn.prodMk an.continuousOn
  have nonempty : B.Nonempty := ⟨(p,_),center,sign_mem σ h.positive⟩
  have conn : IsConnected B :=
    ⟨nonempty,((convex_ball _ _).prod (sector_convex σ r)).isPreconnected⟩
  refine ⟨graph_open ho an (fun _ hz => h.inverse (hs hz)),conn.image _ hc,?_,?_⟩
  · have ht : ContinuousAt (fun a => (p,a)) (S (p,0)) :=
      continuousAt_const.prodMk continuousAt_id
    rw [← h.chart.start]
    apply closure_mono _ (mem_closure_image ht (h.incident center σ).2.2.1)
    rintro _ ⟨a,ha,rfl⟩
    exact slice_subset center ha
  rintro _ ⟨z,hz,rfl⟩
  have eq : W (graphMap S z) = z.2 := h.right _ (hs hz)
  exact ⟨h.contained _ (hs hz),eq.symm ▸ hz.2.2⟩

end
end StructureCompetition.Transition45
