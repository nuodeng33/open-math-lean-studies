module

public import StructureCompetition.Transition45.OpenChart

/-! On every nearby four-dimensional slice the sign regions are open, connected and incident at one point. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {x : Shape} {W S : P × Shape → Shape}
open Metric
variable {q : P} {V : Set (P × Shape)} {r : ℝ} {σ : Signs}

def region (S : P × Shape → Shape) (q : P) (r : ℝ) (σ : Signs) :=
  (fun z => S (q,z)) '' sector σ r

omit [NormedSpace ℝ P] in
theorem pair_in {z : Shape} (hq : q ∈ ball p r) (hz : z ∈ ball (0:Shape) r) :
    (q,z) ∈ ball (p,(0:Shape)) r := by
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨hq,hz⟩

theorem SignedNeighborhood.inverse (h : SignedNeighborhood W S p x r V)
    {z} (hz : z ∈ ball (p,(0:Shape)) r) : Regular S z := by
  refine inverse_regular (h.original z hz) (h.analytic z hz) ?_
  exact (isOpen_ball.eventually_mem hz).mono h.right

theorem SignedNeighborhood.incident (h : SignedNeighborhood W S p x r V)
    (hq : q ∈ ball p r) (σ : Signs) :
    IsOpen (region S q r σ) ∧ IsConnected (region S q r σ) ∧
    S (q,0) ∈ closure (region S q r σ) ∧
    ∀ a ∈ region S q r σ, (q,a) ∈ V ∧ chamber σ (W (q,a)) := by
  have cont {y} (hy : y ∈ ball (0:Shape) r) : ContinuousAt (fun z => S (q,z)) y :=
    (h.analytic _ (pair_in hq hy)).continuousAt.comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl
  have center : (0:Shape) ∈ ball (0:Shape) r := mem_ball_self h.positive
  refine ⟨slice_open (sector_open σ r) (fun _ hy => h.analytic _ (pair_in hq hy.1))
    (fun _ hy => h.inverse (pair_in hq hy.1)),?_,?_,?_⟩
  · apply IsConnected.image (s := sector σ r)
      ⟨sector_nonempty σ h.positive,(sector_convex σ r).isPreconnected⟩
    exact fun _ hy => (cont hy.1).continuousWithinAt
  · exact mem_closure_image (cont center) (sector_boundary σ h.positive)
  rintro _ ⟨a,ha,rfl⟩
  have hz := pair_in hq ha.1
  refine ⟨h.contained _ hz,?_⟩
  rw [show W (q,S (q,a)) = a from h.right _ hz]
  exact ha.2

end
end StructureCompetition.Transition45
