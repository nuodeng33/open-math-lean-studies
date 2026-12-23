module

public import StructureCompetition.Transition45.SingleSlot

/-! The two count statements for 41 remaining coordinates and four specified slots, with the table fixed. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

open Asymptotics Metric
abbrev Params := (ℝ × Along) × Shape
abbrev Family (X : Type*) := ∀ i, Tag i → Params → X
abbrev Source (X : Type*) := Params × X

variable {X Y M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : Source X → Y} {G : Set (Source X)} {D : Source X → ℝ}
    {p : Along} {x : Shape} {y : Site → X} {W S : Params → Shape}
    {b : Family X} {u : Site → Set X} {m : Source X → M} {k : Source X → ℝ} {r : ℝ}

def common (S : Params → Shape) (p : Along) (τ : ℝ) := ((τ,p),path S p τ)

def allRegions (U : Set X) (F : Source X → Y) (G : Set (Source X))
    (m : Source X → M) (k : Source X → ℝ) (S : Params → Shape)
    (p : Along) (r τ : ℝ) (σ : Signs) :=
  IsOpen (hall S p r τ σ) ∧ IsConnected (hall S p r τ σ) ∧
    (p,path S p τ) ∈ closure (hall S p r τ σ) ∧
    (∀ a ∈ hall S p r τ σ, (validFiber U F G (place τ a)).ncard = bits σ) ∧
    (∃ A ⊆ hall S p r τ σ, IsOpen A ∧ hall S p r τ σ ⊆ closure A ∧
      ∀ a ∈ A, Counted U F G m k σ (place τ a)) ∧
    IsOpen (region S (τ,p) r σ) ∧ IsConnected (region S (τ,p) r σ) ∧
    path S p τ ∈ closure (region S (τ,p) r σ) ∧
    (∀ a ∈ region S (τ,p) r σ, (validFiber U F G ((τ,p),a)).ncard = bits σ) ∧
    ∃ E ⊆ region S (τ,p) r σ, IsOpen E ∧ region S (τ,p) r σ ⊆ closure E ∧
      ∀ a ∈ E, Counted U F G m k σ ((τ,p),a)

def distinguishes (W : Params → Shape) (S : Params → Shape) (p : Along) (r τ : ℝ) :=
  ∀ i j : Signs, i ≠ j →
    Disjoint (hall S p r τ i) (hall S p r τ j) ∧
    Disjoint (region S (τ,p) r i) (region S (τ,p) r j) ∧
    ∀ a ∈ hall S p r τ i, chamber i (W (place τ a))

theorem different {i j : Signs} {z : Shape} (ne : i ≠ j) (a : chamber i z) (b : chamber j z) :
    False := ne (funext fun k => Bool.eq_iff_iff.mpr ((a.positive k).symm.trans (b.positive k)))

theorem SignedNeighborhood.distinct_regions {V : Set Params}
    (h : SignedNeighborhood W S (0,p) x r V) {τ : ℝ} (ht : τ ∈ ball (0:ℝ) r) :
    distinguishes W S p r τ := by
  intro i j ne
  have good (s) (z) (hz : z ∈ Transition45.hall S p r τ s) :=
    ((h.halls ht s).2.2.2 _ hz).2
  refine ⟨disjoint_left.mpr fun z a b => different ne (good i z a) (good j z b),
    disjoint_left.mpr fun z a b => ?_,good i⟩
  exact different ne (good i (p,z) (hall_contains ht a)) (good j (p,z) (hall_contains ht b))

end
end StructureCompetition.Transition45
