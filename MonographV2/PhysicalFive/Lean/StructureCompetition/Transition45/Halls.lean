module

public import StructureCompetition.Transition45.FixedTable

/-! The full sign regions remain open and connected with a fixed table and all other coordinates free. -/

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

theorem SignedNeighborhood.halls [CompleteSpace B] (h : SignedNeighborhood W S (0,p) x r V)
    (hq : q ∈ ball (0:ℝ) r) (σ : Signs) :
    IsOpen (hall S p r q σ) ∧ IsConnected (hall S p r q σ) ∧
    (p,S ((q,p),0)) ∈ closure (hall S p r q σ) ∧
    ∀ a ∈ hall S p r q σ, place q a ∈ V ∧ chamber σ (W (place q a)) := by
  obtain ⟨ho,_,_,all⟩ := h.joint σ
  have op : IsOpen (hall S p r q σ) := ho.preimage
    (continuous_iff_continuousAt.mpr fun _ => (place_analytic q _).continuousAt)
  have hp : (q,p) ∈ ball (0,p) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨hq,h.positive⟩
  refine ⟨op,?_,?_,fun z hz => all _ hz⟩
  · rw [hall_image hq]
    let A := ball p r ×ˢ sector σ r
    have an : ContinuousOn (graphMap (restrictTable S q)) A := by
      refine continuous_fst.continuousOn.prodMk ?_
      intro z hz
      have here : (q,z.1) ∈ ball (0,p) r := by
        rw [mem_ball,Prod.dist_eq,max_lt_iff]
        exact ⟨hq,hz.1⟩
      exact ((h.analytic _ (pair_in here hz.2.1)).comp_of_eq (place_analytic q z) rfl).continuousAt.continuousWithinAt
    have nonempty : A.Nonempty :=
      ⟨(p,_),mem_ball_self h.positive,sign_mem σ h.positive⟩
    have conn : IsConnected A :=
      ⟨nonempty,((convex_ball _ _).prod (sector_convex σ r)).isPreconnected⟩
    exact conn.image _ an
  have ht : ContinuousAt (fun a => (p,a)) (S ((q,p),0)) :=
    continuousAt_const.prodMk continuousAt_id
  apply closure_mono _ (mem_closure_image ht (h.incident hp σ).2.2.1)
  rintro _ ⟨a,ha,rfl⟩
  exact hall_contains hq ha

end
end StructureCompetition.Transition45
