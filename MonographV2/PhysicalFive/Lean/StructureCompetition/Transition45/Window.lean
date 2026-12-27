module

public import StructureCompetition.Transition45.WitnessLift

/-! Simultaneous control of seven local solution lists and all shape tests in the signed coordinates. -/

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

def Window (U : Set X) (F : (P × Shape) × X → Y) (G : Set ((P × Shape) × X))
    (m : (P × Shape) × X → M) (k : (P × Shape) × X → ℝ)
    (W : P × Shape → Shape) (b : ∀ i, Tag i → P × Shape → X) :=
  {z : P × Shape | (∀ i, b (ordinary i) () z ∈ validFiber U F G z) ∧
    ∀ σ, chamber σ (W z) → Zone U F G m k b σ z}

theorem SevenData.window [CompleteSpace P] [CompleteSpace X]
    (h : SevenData F G D (p,x) y W b) (rank : Regular W (p,x))
    (hm : ∀ z, AnalyticAt ℝ m z) (hk : ∀ z, AnalyticAt ℝ k z)
    {A : Site → Set X} (ha : ∀ i, A i ∈ 𝓝 (y i)) :
    ∃ (u : Site → Set X) (S : P × Shape → Shape) (r : ℝ),
      (∀ i, IsOpen (u i) ∧ y i ∈ u i ∧ u i ⊆ A i) ∧
      (∀ i j, i ≠ j → Disjoint (u i) (u j)) ∧
      SignedNeighborhood W S p x r (Window (⋃ i, u i) F G m k W b) := by
  obtain ⟨u,ha,sep,prog⟩ := h.neighborhoods ha
  have good : Window (⋃ i, u i) F G m k W b ∈ 𝓝 (p,x) := prog.three.and (prog.zone hm hk)
  obtain ⟨S,r,ok⟩ := transverse h.analytic rank h.zero good
  exact ⟨u,S,r,ha,sep,ok⟩

variable (S) in
def cross (q : P) := (q,S (q,0))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem SignedNeighborhood.across (h : SignedNeighborhood W S p x r (Window U F G m k W b))
    (hq : q ∈ ball p r) :
    W (cross S q) = 0 ∧ ∀ i, b (ordinary i) () (cross S q) ∈ validFiber U F G (cross S q) := by
  have hz := pair_in hq (mem_ball_self h.positive)
  exact ⟨h.right _ hz,(h.contained _ hz).1⟩

end
end StructureCompetition.Transition45
