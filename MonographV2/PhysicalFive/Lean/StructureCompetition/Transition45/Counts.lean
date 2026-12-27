module

public import StructureCompetition.Transition45.Separation

/-! Count every solution in a fixed set and every value of a possibly varying shape map. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y S I : Type*} [TopologicalSpace X] [MetricSpace S] {K : Set X} {p : P}
    {f : P × X → Y} {y : Y} {v : P × X → S} {s : I → X} {δ : ℝ} {G : Set (P × X)}

def fiber (K : Set X) (f : P × X → Y) (y : Y) (p : P) : Set X :=
  {x | x ∈ K ∧ f (p,x) = y}

def shapes (K : Set X) (f : P × X → Y) (y : Y) (v : P × X → S) (p : P) : Set S :=
  (fun x => v (p,x)) '' fiber K f y p

structure ListAt (K : Set X) (f : P × X → Y) (y : Y) (v : P × X → S)
    (G : Set (P × X)) (δ : ℝ) (p : P) (s : I → X) : Prop where
  exact_range : fiber K f y p = range s
  inside : ∀ i, s i ∈ interior K
  guarded : ∀ i, (p,s i) ∈ G
  apart : Separated δ (fun i => v (p,s i))

theorem ListAt.range_shapes (h : ListAt K f y v G δ p s) :
    shapes K f y v p = range (fun i => v (p,s i)) := by
  rw [shapes,h.exact_range]
  exact (Set.range_comp (fun x => v (p,x)) s).symm

theorem ListAt.all (h : ListAt K f y v G δ p s) :
    ∀ x ∈ fiber K f y p, x ∈ interior K ∧ (p,x) ∈ G := by
  rw [h.exact_range]
  rintro _ ⟨i,rfl⟩
  exact ⟨h.inside i,h.guarded i⟩

theorem ListAt.count [Finite I] (h : ListAt K f y v G δ p s) (hd : 0 < δ) :
    (fiber K f y p).Finite ∧ (shapes K f y v p).Finite ∧
    (fiber K f y p).ncard = Nat.card I ∧ (shapes K f y v p).ncard = Nat.card I := by
  have hi := h.apart.injective hd
  have hs : Function.Injective s := fun _ _ he => hi (congrArg (fun x => v (p,x)) he)
  rw [h.range_shapes,h.exact_range]
  exact ⟨finite_range _,finite_range _,ncard_range_of_injective hs,ncard_range_of_injective hi⟩

end
end StructureCompetition.Transition45
