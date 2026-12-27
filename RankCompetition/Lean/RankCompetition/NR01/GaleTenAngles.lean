module

public import RankCompetition.NR01.GaleTenRules

/-!
# Local edge and angle data for the forty marked positions
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Forty

def gap (i j : Fin 40) : ℕ := min (i-j).val (j-i).val

def Visible (A H : Family) (U : Face) (k : Label) : Prop :=
  k ∈ transverse A U ∧ ∀ R ∈ block A U, ∀ S ∈ A, arrow R k S → S ∉ H

def CleanAt (A H : Family) (U : Face) : Prop := Disjoint H (near A U)

def Close (H : Family) (X : Face) : Prop := ∃ Z ∈ H, adj X Z

def triple (p q r s : ℕ) : Prop :=
  p < s ∧ s < r ∧ r < q ∧ q < 40 ∧
  chordDet (spin 40 ^ 0) (spin 40 ^ q) (spin 40 ^ 1) (spin 40 ^ r)
    (spin 40 ^ p) (spin 40 ^ s) = 0

def through (A : Family) (g : Face → Fin 40) (R : Face) (k : Label) (t : ℕ) : Prop :=
  ∀ S ∈ A, arrow R k S → (g S).val = t

structure Local (A H : Family) (u : Face → Fin 40) (U : Face) where
  X : Face
  Y : Face
  Z : Face
  centers : block A U = {X,Y,Z}
  g : Face → Fin 40
  gap_eq : ∀ R S, gap (u R) (u S) = gap (g R) (g S)
  p : ℕ
  first : (g X).val = 0
  second : (g Y).val = 1
  last : (g Z).val = p
  shape : p = 2 ∨ (4 ≤ p ∧ p ≤ 21 ∧ Close H X)
  directions : ∀ k, Visible A H U k →
    ∃ q r s : ℕ, triple p q r s ∧ through A g X k q ∧ through A g Y k r ∧ through A g Z k s
  exits : p ≠ 2 ∨ CleanAt A H U →
    (∃ k, Visible A H U k ∧ through A g X k 39) ∧
    (∃ k, Visible A H U k ∧ through A g Z k (p+1))

structure Evidence (A H : Family) (u : Face → Fin 40) : Prop extends Basic40 A H where
  pure : ∀ X ∈ A, X.card = 5
  unique : ∀ X ∈ A, ∀ k, ∀ Y ∈ A, ∀ Z ∈ A, arrow X k Y → arrow X k Z → Y = Z
  injective : Set.InjOn u (↑(A \ H) : Set Face)
  adjacent : ∀ R ∈ A \ H, ∀ S ∈ A \ H, gap (u R) (u S) = 1 →
    adj R S ∨ Close H R ∧ Close H S
  local_data : ∀ U : Face, U.card = 6 → (block A U).card = 3 →
    Disjoint H (block A U) → (H ∩ near A U).card ≤ 1 → Nonempty (Local A H u U)

end Forty

end RankCompetition.NR01.Odd.Ten
