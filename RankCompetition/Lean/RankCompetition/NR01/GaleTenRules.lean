module

public import RankCompetition.NR01.GaleTenScene

/-!
# Local tests on five-element active sets in ten labels
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

def adj (X Y : Face) : Prop := (X ∩ Y).card = 4

def block (A : Family) (U : Face) : Family := A.filter fun X => X ⊆ U

def near (A : Family) (U : Face) : Family :=
  A.filter fun Z => ∃ X ∈ block A U, adj X Z

def transverse (A : Family) (U : Face) : Face :=
  U.filter fun k => ∀ X ∈ block A U, k ∈ X

def arrow (X : Face) (k : Label) (Y : Face) : Prop :=
  k ∈ X ∧ k ∉ Y ∧ X.erase k ⊆ Y

def singular (H : Family) (X : Face) : Prop := 2 ≤ (H.filter (adj X)).card

def agree (A : Family) (X Y : Face) (k : Label) : Prop :=
  ∀ Z ∈ A, ∀ V ∈ A, arrow X k Z → arrow Y k V → adj Z V

def flat (A : Family) (U : Face) (k : Label) : Prop :=
  ∀ X ∈ block A U, ∀ Y ∈ block A U, X ≠ Y → agree A X Y k

def partner (A H : Family) (U X Y Z : Face) : Prop :=
  ∀ k ∈ transverse A U ∩ Z, ∀ R ∈ A, ∀ S ∈ A,
    arrow X k R → arrow Y k S → adj R S ∨ singular H R ∨ singular H S

structure Rules (n : ℕ) (A H : Family) : Prop where
  sub : H ⊆ A
  size : H.card + n = A.card
  tetra : ∀ U : Face, U.card = 6 → (block A U).card = 4 →
    Disjoint H (block A U) → (A.card = 42 ∨ Disjoint H (near A U)) →
    2 ≤ (H ∩ near A U).card

structure Rules39 (A H : Family) : Prop extends Rules 39 A H where
  complete : ∀ U : Face, U.card = 6 → (block A U).card = 3 →
    Disjoint H (near A U) →
    2 ≤ ((transverse A U).filter fun k => flat A U k).card
  single : A.card = 42 → ∀ U : Face, U.card = 6 → (block A U).card = 3 →
    Disjoint H (block A U) → ∀ Z, H ∩ near A U = {Z} →
    ∀ X ∈ block A U, adj X Z → ∃ Y ∈ block A U, X ≠ Y ∧ partner A H U X Y Z

structure Basic40 (A H : Family) : Prop extends Rules 40 A H where
  apart : ∀ U V : Face, U.card = 6 → V.card = 6 → U ≠ V →
    (block A U).card = 3 → (block A V).card = 3 →
    Disjoint H (near A U) → Disjoint H (near A V) →
    Disjoint (block A U) (block A V)

end RankCompetition.NR01.Odd.Ten
