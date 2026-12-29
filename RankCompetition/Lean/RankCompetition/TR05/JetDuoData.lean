module

public import RankCompetition.TR05.JetCircuitRoutes
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Sqrt

/-!
Pairs of jets with separate destinations for their two sets of internal variations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Duo

/-- A single source consists of two nonempty jets. Every off-diagonal
interaction goes to the first receiver, while the second only receives
the internal motion of the second jet. -/
structure Data (I : Type) where
  p : I → ℕ
  l : I → ℕ
  f : Equiv.Perm I
  link : Equiv.Perm I

namespace Data
variable {I : Type} (D : Data I)

def size (i : I) := D.p i + D.l i
def first (i : I) := (D.p i - 1)^2 + 2*D.p i*D.l i
def last (i : I) := (D.l i - 1)^2
def second (i : I) := D.f (D.link i)

structure Valid [Fintype I] (a b r : ℕ) : Prop where
  pos : ∀ i, 0 < D.p i ∧ 0 < D.l i
  count : (∑ i, D.size i) = r
  fewer : 2*Fintype.card I < r
  different : ∀ i, D.f i ≠ i
  partners : ∀ i, D.link i ≠ i
  cycle : ∀ i, D.second i ≠ i
  widths : ∀ i, D.size i + D.size (D.f i) ≤ a
  fit : ∀ i, (D.l i + D.size (D.second i) ≤ a ∧
    D.l i + D.size (D.link i) + D.size (D.second i) ≤ b) ∨
    D.size (D.second i) + D.p (D.link i) + D.l i + 1 ≤ a + if a < b then 1 else 0
  capacity : ∀ i, r - D.size (D.second i) + D.first (D.link i) + D.last i ≤
    (a - D.size (D.second i))*(b - D.size (D.second i))

end Data

def Allocated (a b c r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (D : Data I), Fintype.card I = c ∧ D.Valid a b r

variable {a b c h r q s : ℕ}

/-- Direct check of one last-stage estimate. -/
structure Large (a b c r q : ℕ) : Prop where
  min : 4 ≤ q
  order : a ≤ b
  width : 2*(q+1) ≤ a
  wide : 2*(q+1) + (q-2) ≤ b
  margin : 4*(a+b-2) ≤ (q-2)^2
  blocks : 3 ≤ c
  dimension : r*(a+b+c-2) ≤ a*b*c
  base : q*c ≤ r
  top : r < (q+1)*c

theorem allowance (hq : 4 ≤ q) (hh : 4*h ≤ (q-2)^2) (ht : s ≤ h) :
    (Nat.sqrt s)^2 ≤ s ∧ s ≤ (Nat.sqrt s)^2+(q-2) ∧ Nat.sqrt s+1 ≤ q-2 := by
  have ha := Nat.sqrt_le s
  have hb := Nat.lt_succ_sqrt s
  rw [← sq] at ha
  rw [← sq] at hb
  have hx : 2*Nat.sqrt s ≤ q-2 := by nlinarith
  exact ⟨ha,by nlinarith,by omega⟩

end RankCompetition.TR05.Jet.Duo
