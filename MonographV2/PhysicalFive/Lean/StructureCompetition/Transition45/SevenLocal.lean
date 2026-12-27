module

public import StructureCompetition.Transition45.SevenData

/-! One choice of seven neighborhoods gives the stated count in every adjacent chamber. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {p : P} {F : P × X → Y} {G : Set (P × X)} {D : P × X → ℝ}
    {y : Site → X} {W : P → Shape} {b : ∀ i, Tag i → P → X}

theorem SevenData.analytic (h : SevenData F G D p y W b) : AnalyticAt ℝ W p := by
  apply AnalyticAt.pi (f := fun i q => W q i)
  intro i
  refine Fin.cases ?_ (fun j => (h.folds j).analytic) i
  rw [h.disc]
  obtain ⟨ha,hb⟩ := h.regular (.inr ())
  exact h.disc_analytic.comp_of_eq (analyticAt_id.prod ha) (Prod.ext rfl hb.start)

variable {U : Set X}

def Program (F : P × X → Y) (G : Set (P × X)) (p : P) (U : Set X)
    (W : P → Shape) (b : ∀ i, Tag i → P → X) : Prop :=
  Local F G p U (label b) (visible (active W)) (regularRegion (clear W))

theorem SevenData.neighborhoods [CompleteSpace X] (h : SevenData F G D p y W b)
    {A : Site → Set X} (sub : ∀ i, A i ∈ 𝓝 (y i)) :
    ∃ u : Site → Set X, (∀ i, IsOpen (u i) ∧ y i ∈ u i ∧ u i ⊆ A i) ∧
      (∀ i j, i ≠ j → Disjoint (u i) (u j)) ∧ Program F G p (⋃ i, u i) W b :=
  Packet.simultaneous h.separate h.packet sub

theorem Program.three (h : Program F G p U W b) :
    ∀ᶠ q in 𝓝 p, ∀ i, b (ordinary i) () q ∈ validFiber U F G q := by
  unfold Program at h
  exact h.sound.mono fun _ h i => h ⟨ordinary i,()⟩ trivial

theorem Program.count {S : Type*} (h : Program F G p U W b) (m : P × X → S) :
    ∀ᶠ q in 𝓝 p, ∀ σ : Signs, chamber σ (W q) →
      (validFiber U F G q).Finite ∧ (validFiber U F G q).ncard = bits σ ∧
      (Distinct m (label b) (visible (active W)) q →
        (seen U F G m q).Finite ∧ (seen U F G m q).ncard = bits σ) := by
  unfold Program at h
  filter_upwards [h.count,h.shape_count m] with q hc hm
  intro σ side
  rw [← side.visible]
  exact ⟨(hc side.clear_all).1,(hc side.clear_all).2,hm side.clear_all⟩

end
end StructureCompetition.Transition45
