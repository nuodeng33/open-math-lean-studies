module

public import LogRank.ChoiceMixArea

/-! Apply the gate count to the independent subtrees of the actual address table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ChoiceTree

open Finset FourTree ParityGrid
open scoped Classical
variable {X Y A B : Type} {K n q e e' : ℕ}

theorem Cap.pull {f : X → Y → Bool} (h : Cap f K)
    {l : A → X} {r : B → Y} (hl : Function.Injective l) (hr : Function.Injective r) :
    Cap (fun a b => f (l a) (r b)) K := by
  intro U V t ht
  rw [← card_image_of_injective U hl,← card_image_of_injective V hr]
  apply h _ _ t
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact ht a ha b hb

def pair (a : Leaf (n+1) → X) : Pairs (Leaf n → X) :=
  ((sub a 0,sub a 2),(sub a 1,sub a 3))

theorem pair_inj : Function.Injective (pair (n := n) (X := X)) := by
  intro a b h
  have h₀ := congrArg (fun p : Pairs (Leaf n → X) => p.1.1) h
  have h₁ := congrArg (fun p : Pairs (Leaf n → X) => p.2.1) h
  have h₂ := congrArg (fun p : Pairs (Leaf n → X) => p.1.2) h
  have h₃ := congrArg (fun p : Pairs (Leaf n → X) => p.2.2) h
  apply (FourTree.split X).injective
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂
  exact h₃

theorem swap_inj : Function.Injective (fun a : Leaf (n+1) → X => (pair a).swap) := by
  intro a b h
  apply pair_inj
  exact congrArg Prod.swap h

theorem word_card [Fintype X] (n : ℕ) :
    Fintype.card (Leaf (n+1) → X) = Fintype.card (Leaf n → X)^4 := by
  rw [Fintype.card_congr (FourTree.split X),Fintype.card_fun,Fintype.card_fin]

def Rate [Fintype X] [Fintype Y] (f : X → Y → Bool) (e : ℕ) : Prop :=
  ∃ K, Cap f K ∧ 2^e * K ≤ Fintype.card X * Fintype.card Y

private theorem cube {m : ℕ} (he : e'+5 ≤ 3*e) (hk : 2^e*K ≤ m) :
    2^e' * (32*K^3*m) ≤ m^4 := by
  calc
    _ = 2^(e'+5) * K^3 * m := by rw [pow_add]; ring
    _ ≤ 2^(3*e) * K^3 * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) he))
    _ = (2^e*K)^3 * m := by rw [mul_pow,← pow_mul,Nat.mul_comm 3 e]
    _ ≤ m^3 * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 3)
    _ = _ := (pow_succ _ 3).symm

theorem next (h : Rate (address n q) e) (he : e'+5 ≤ 3*e) :
    Rate (address (n+1) q) e' := by
  obtain ⟨K,hK,hc⟩ := h
  have h' : Cap (address (n+1) q)
      (32*K^3*(Fintype.card (Word n q) * Fintype.card (Label n q))) :=
    hK.step_bound.pull pair_inj swap_inj
  refine ⟨_,h',?_⟩
  apply (cube he hc).trans_eq
  rw [mul_pow]
  exact congrArg₂ Nat.mul (word_card (X := Fin q → Bool) n).symm
    (word_card (X := Fin q) n).symm

end LogRank.ChoiceTree
