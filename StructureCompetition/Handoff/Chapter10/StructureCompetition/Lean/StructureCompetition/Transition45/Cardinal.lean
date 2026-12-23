module

public import StructureCompetition.Transition45.Union

/-! Exact finite counts for all roots and, when separated, for all their observed shapes. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Zero Y] {p : P} {x : X}
    {F : P × X → Y} {G : Set (P × X)} {U : Set X}
    {b : I → P → X} {V : P → I → Prop} {R : P → Prop}
variable {J : I → Type*} {y : I → X} {u : I → Set X}
    {s : ∀ i, J i → P → X} {vis : ∀ i, P → J i → Prop} {off : I → P → Prop}

def visibleCount (V : P → I → Prop) (q : P) := Nat.card {i // V q i}

def Distinct {S : Type*} (m : P × X → S) (b : I → P → X) (V : P → I → Prop) (q : P) :=
  ∀ i j, V q i → V q j → m (q,b i q) = m (q,b j q) → i = j

def seen {S : Type*} (U : Set X) (F : P × X → Y) (G : Set (P × X))
    (m : P × X → S) (q : P) :=
  (fun x => m (q,x)) '' validFiber U F G q

theorem Local.exhaust (h : Local F G p U b V R) :
    ∀ᶠ q in 𝓝 p, R q →
      validFiber U F G q = range (fun i : {i // V q i} => b i.1 q) := by
  filter_upwards [h.sound,h.complete] with q ok all
  intro hr
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := all hr a ha
    exact ⟨⟨i,hi⟩,rfl⟩
  rintro ⟨i,rfl⟩
  exact ok _ i.property

theorem Local.count [Finite I] (h : Local F G p U b V R) :
    ∀ᶠ q in 𝓝 p, R q → (validFiber U F G q).Finite ∧
      (validFiber U F G q).ncard = visibleCount V q := by
  filter_upwards [h.exhaust,h.unique] with q eq inj
  intro hr
  rw [eq hr]
  exact ⟨finite_range _,ncard_range_of_injective fun i j he =>
    Subtype.ext (inj i.1 j.1 i.property j.property he)⟩

theorem Local.shape_count [Finite I] {S : Type*} (h : Local F G p U b V R) (m : P × X → S) :
    ∀ᶠ q in 𝓝 p, R q → Distinct m b V q →
      (seen U F G m q).Finite ∧ (seen U F G m q).ncard = visibleCount V q := by
  filter_upwards [h.exhaust] with q eq
  intro hr inj
  rw [seen,eq hr,← Set.range_comp]
  exact ⟨finite_range _,ncard_range_of_injective fun i j he =>
    Subtype.ext (inj i.1 j.1 i.property j.property he)⟩

end
end StructureCompetition.Transition45
