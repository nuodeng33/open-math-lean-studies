module

public import StructureCompetition.Transition45.SignedBox

/-! Four independent signed rows give analytic target coordinates, uniformly over the remaining entries. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {p : P} {x : Shape} {W S : P × Shape → Shape}
open Metric

structure SignedNeighborhood (W S : P × Shape → Shape) (p : P) (x : Shape)
    (r : ℝ) (V : Set (P × Shape)) : Prop where
  chart : Chart W p x 0 S
  positive : 0 < r
  analytic : ∀ z ∈ ball (p,(0:Shape)) r, AnalyticAt ℝ S z
  right : ∀ z ∈ ball (p,(0:Shape)) r, W (z.1,S z) = z.2
  original : ∀ z ∈ ball (p,(0:Shape)) r, AnalyticAt ℝ W (z.1,S z)
  open_at : ∀ z ∈ ball (p,(0:Shape)) r, Regular W (z.1,S z)
  contained : ∀ z ∈ ball (p,(0:Shape)) r, (z.1,S z) ∈ V
  unique : ∀ᶠ z in 𝓝 (p,x), W z = 0 → S (z.1,0) = z.2

theorem transverse (ha : AnalyticAt ℝ W (p,x)) (hi : Regular W (p,x))
    (he : W (p,x) = 0) {V : Set (P × Shape)} (good : V ∈ 𝓝 (p,x)) :
    ∃ S r, SignedNeighborhood W S p x r V := by
  obtain ⟨S,h⟩ := chart ha hi he
  have near := h.inverse.eventually_analyticAt.and (h.right.and
    ((h.section.eventually ha.eventually_analyticAt).and
      ((h.section.eventually (hi.near ha)).and (h.section.eventually good))))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨S,r,h,hr,fun _ hz => (sub hz).1,fun _ hz => (sub hz).2.1,
    fun _ hz => (sub hz).2.2.1,fun _ hz => (sub hz).2.2.2.1,
    fun _ hz => (sub hz).2.2.2.2,?_⟩
  filter_upwards [h.left] with z hz hz'
  rwa [hz'] at hz

end
end StructureCompetition.Transition45
