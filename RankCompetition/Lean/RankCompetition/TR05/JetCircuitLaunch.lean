module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Defs

/-!
An incidence pattern for three modes. The two projections away from a
source are allowed to carry separate parts of its angular variation.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace RankCompetition.TR05.Jet.Circuit

/-- Each row has a core of size s and optionally an additional singleton.
A bypass sends its full core to the second target and uses no singleton. -/
structure Layout (I : Type) where
  s : I → ℕ
  extra : I → Bool
  bypass : I → Bool
  main : Equiv.Perm I
  side : I → I

namespace Layout
variable {I : Type} (L : Layout I)

def size (i : I) := L.s i + if L.extra i then 1 else 0
def marked (i : I) : Prop := L.extra i = true ∨ L.bypass i = true
def primary (i : I) := if L.bypass i then 0 else (L.s i - 1)^2
def second (i : I) := if L.bypass i then (L.s i - 1)^2 else 2 * L.s i

structure Valid [Fintype I] (a b r : ℕ) : Prop where
  core : ∀ i, 0 < L.s i
  noBoth : ∀ i, L.bypass i = true → L.extra i = false
  count : (∑ i, L.size i) = r
  fewer : (∑ i, (if L.extra i then 2 else 1 : ℕ)) < r
  different : ∀ i, L.main i ≠ i
  apart : ∀ i, L.marked i → L.side i ≠ i ∧ L.side i ≠ L.main i
  unique : ∀ i j, L.marked i → L.marked j → L.side i = L.side j → i = j
  widths : ∀ i, L.size i + L.size (L.main i) ≤ a
  capacity : ∀ i, let j := L.main i
                  r - L.size j + L.primary i ≤ (a - L.size j)*(b - L.size j)
  secondary : ∀ i k, L.marked k → L.main i = L.side k →
    L.size k + L.size (L.side k) ≤ a ∧
    (L.size i + L.size k + L.size (L.side k) ≤ b ∨
      (L.size i + L.size k + L.size (L.side k) ≤ a+1 ∧
        L.extra i = false ∧ L.bypass i = false ∧ 2 ≤ L.s i) ∨
      (L.extra k = true ∧ L.size i + L.size (L.side k) + 2 ≤ a)) ∧
    r - L.size (L.side k) + L.primary i + L.second k ≤
      (a - L.size (L.side k))*(b - L.size (L.side k))

end Layout

def Scheduled (a b c r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (L : Layout I), Fintype.card I = c ∧ L.Valid a b r

end RankCompetition.TR05.Jet.Circuit
