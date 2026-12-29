module

public import LogRank.RelayExamples

/-! One bit lets the two players join protocols across one input and intersect their regions on the other. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {R S R' : Finset X} {C T C' : Finset Y}

theorem transpose (hp : Relay.Patch f R C c) : Relay.Patch (Function.swap f) C R c := by
  obtain ⟨P,hd,he⟩ := hp
  obtain ⟨Q,hq,hw⟩ := swap_protocol P
  refine ⟨Q,hq.trans_le hd,fun y hy x hx => ?_⟩
  rw [hw]
  exact he x hx y hy

theorem glue (hp : Relay.Patch f R C c) (hq : Relay.Patch f S T c) :
    Relay.Patch f (R ∩ S) (C ∪ T) (c+1) := by
  obtain ⟨P,hd,he⟩ := hp
  obtain ⟨Q,hd',he'⟩ := hq
  refine ⟨.sendRight (fun y => decide (y ∈ C)) (fun b => if b then P else Q),?_,?_⟩
  · simp only [Protocol.depth,Bool.false_eq_true,↓reduceIte]
    omega
  intro x hx y hy
  by_cases h : y ∈ C
  · simpa only [Protocol.eval,decide_eq_true h,↓reduceIte] using he x (mem_inter.mp hx).1 y h
  · have ht := (mem_union.mp hy).resolve_left h
    simpa [Protocol.eval,h] using he' x (mem_inter.mp hx).2 y ht

theorem empty (f : X → Y → Bool) (A : Finset X) (c : ℕ) :
    Relay.Patch f A ∅ c :=
  ⟨.leaf false,Nat.zero_le _,fun _ _ _ h => False.elim (notMem_empty _ h)⟩

def Frequent (f : X → Y → Bool) (u v : ℝ) (c : ℕ) : Prop :=
  ∀ (U : Finset X) (V : Finset Y), ∃ (A : Finset X) (B : Finset Y),
    A ⊆ U ∧ B ⊆ V ∧ u * U.card ≤ A.card ∧ v * V.card ≤ B.card ∧ Relay.Patch f A B c

end LogRank.Polar
