module

public import LogRank.GateBatch

/-! A random label at each leaf. Only the labels already used in
that leaf can create a dependency. The price for a collision is
averaged before taking another column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u : ℕ}

abbrev Label (n q : ℕ) := Leaf n → Fin q
abbrev Rows (t n q : ℕ) := Fin t → Label n q
abbrev Dictionary (t n q : ℕ) := Fin t → Leaf n → Fin q → Bool
abbrev Refresh (t n : ℕ) := Fin t → Leaf n → Bool

def used (a : Rows t n q) (c : Rows m n q) (j : Leaf n) : Finset (Fin q) :=
  (univ.image fun i => a i j) ∪ (univ.image fun i => c i j)

def spent (a : Rows t n q) (c : Rows m n q) (y : Label n q) :=
  univ.filter fun j => y j ∈ used a c j

@[simp] theorem mem_spent (a : Rows t n q) (c : Rows m n q) (y : Label n q) (j : Leaf n) :
    j ∈ spent a c y ↔ y j ∈ used a c j := by simp [spent]

theorem used_size (a : Rows t n q) (c : Rows m n q) (j : Leaf n) :
    (used a c j).card ≤ t+m := by
  unfold used
  apply (card_union_le _ _).trans
  simpa only [card_univ,Fintype.card_fin] using
    Nat.add_le_add (card_image_le (s := univ) (f := fun i => a i j))
      (card_image_le (s := univ) (f := fun i => c i j))

theorem from_row (a : Rows t n q) (c : Rows m n q) (y : Label n q) (j : Leaf n)
    (i : Fin t) (h : a i j = y j) : j ∈ spent a c y :=
  (mem_spent _ _ _ _).mpr (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,h⟩))

theorem from_col (a : Rows t n q) (c : Rows m n q) (y : Label n q) (j : Leaf n)
    (i : Fin m) (h : c i j = y j) : j ∈ spent a c y :=
  (mem_spent _ _ _ _).mpr (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,h⟩))

def alphabet (n t u : ℕ) := 4*t*4^u*4^n

theorem alphabet_pos (n u : ℕ) (ht : 0 < t) : 0 < alphabet n t u := by
  unfold alphabet
  positivity

end LogRank.FourTree
