module

public import LogRank.SlicePaint

/-! Let one group of axes vary. The exceptional coordinate is harmless outside its own group. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable [Fintype X] {g : (Fin q → X) → B → Bool} {P : Plan g a}

def vary (P : Plan g a) (x₀ : X) (tag : Fin q → Fin h) (j : Fin h) (p : Fin q → X) (i : Fin q) :=
  if i ∈ P.frozen ∨ tag i ≠ j then x₀ else p i

def tint (P : Plan g a) (x₀ : X) (tag : Fin q → Fin h) (j : Fin h) :=
  P.color ∘ vary P x₀ tag j

def rejected (P : Plan g a) (x₀ : X) (tag : Fin q → Fin h) (c : Fin h → Bits (4*a))
    (z : B) :=
  P.frozen ∪ (univ.filter fun i => tag i = tag (P.extra z)) ∪
    univ.biUnion (fun j => lost (tint P x₀ tag j) (c j))

def EvenTags (tag : Fin q → Fin h) (u : ℕ) :=
  ∀ j, (univ.filter fun i => tag i = j).card ≤ u

variable {tag : Fin q → Fin h} {x₀ : X} {c' : Fin h → Bits (4*a)}

theorem rejected_size (ht : EvenTags tag u)
    (hc : ∀ j, (lost (tint P x₀ tag j) (c' j)).card ≤ 8*(4*a)) (z : B) :
    (rejected P x₀ tag c' z).card ≤ 6*a+u+h*(8*(4*a)) := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · exact (card_union_le _ _).trans (Nat.add_le_add P.size (ht _))
  simpa only [card_univ,Fintype.card_fin] using
    card_biUnion_le_card_mul univ _ _ (fun j _ => hc j)

omit [Fintype X] in
theorem same_tint {p r : Fin q → X} {z : B} {j : Fin h} (hz : tag (P.extra z) ≠ j)
    (hc : tint P x₀ tag j p = tint P x₀ tag j r) :
    g (vary P x₀ tag j p) z = g (vary P x₀ tag j r) z := by
  apply P.determines _ _ hc
  · intro i hi
    simp [vary,hi]
  simp [vary,hz]

theorem rejected_data {z : B} {i} (hi : i ∉ rejected P x₀ tag c' z) :
    i ∉ P.frozen ∧ tag (P.extra z) ≠ tag i ∧
      i ∉ lost (tint P x₀ tag (tag i)) (c' (tag i)) := by
  unfold rejected at hi
  refine ⟨fun h => hi (mem_union_left _ (mem_union_left _ h)),fun h => ?_,fun h => ?_⟩
  · exact hi (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h.symm⟩)))
  exact hi (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,h⟩))

end LogRank.Slice
