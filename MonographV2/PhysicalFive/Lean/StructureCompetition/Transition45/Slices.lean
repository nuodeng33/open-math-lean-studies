module

public import StructureCompetition.Transition45.Window

/-! A finite choice of witnesses persists on all small parameter slices. Generic counts hold on each individual slice. -/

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

def Witnessed (r : ℝ) (S : P × Shape → Shape) (b : ∀ i, Tag i → P × Shape → X)
    (m : (P × Shape) × X → M) (k : (P × Shape) × X → ℝ) (q : P) :=
  ∀ σ, ∃ a ∈ region S q r σ, Simple σ b m k (q,a)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem SignedNeighborhood.zone (h : SignedNeighborhood W S p x r (Window U F G m k W b))
    (hq : q ∈ ball p r) {a : Shape} (ha : a ∈ region S q r σ) :
    Zone U F G m k b σ (q,a) := by
  obtain ⟨ok,sign⟩ := (h.incident hq σ).2.2.2 a ha
  exact ok.2 σ sign

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem SignedNeighborhood.witness (h : SignedNeighborhood W S p x r (Window U F G m k W b))
    (hw : Witnessed r S b m k p) : ∀ᶠ q in 𝓝 p, Witnessed r S b m k q := by
  unfold Witnessed
  refine eventually_all.mpr fun σ => ?_
  obtain ⟨a,⟨u,hu,rfl⟩,ok⟩ := hw σ
  have hp : p ∈ ball p r := mem_ball_self h.positive
  have ha := h.zone hp (σ := σ) (show S (p,u) ∈ region S p r σ from ⟨u,hu,rfl⟩)
  have ht : ContinuousAt (fun q => (q,S (q,u))) p :=
    continuousAt_id.prodMk ((h.analytic _ (pair_in hp hu.1)).continuousAt.comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl)
  exact (Zone.persist (φ := fun q => (q,S (q,u))) ht ha ok).mono
    fun q h => ⟨_,⟨u,hu,rfl⟩,h⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem SignedNeighborhood.slice (h : SignedNeighborhood W S p x r (Window U F G m k W b))
    (hq : q ∈ ball p r) (hw : Witnessed r S b m k q) (σ : Signs) :
    (∀ a ∈ region S q r σ, (validFiber U F G (q,a)).ncard = bits σ) ∧
    ∃ D ⊆ region S q r σ, IsOpen D ∧ region S q r σ ⊆ closure D ∧
      ∀ a ∈ D, Counted U F G m k σ (q,a) := by
  obtain ⟨ho,hc,_⟩ := h.incident hq σ
  exact ⟨fun _ ha => (h.zone hq ha).count,
    Zone.generic (φ := fun a => (q,a)) ho hc.isPreconnected
      (fun _ _ => analyticAt_const.prod analyticAt_id) (fun _ ha => h.zone hq ha) (hw σ)⟩

end
end StructureCompetition.Transition45
