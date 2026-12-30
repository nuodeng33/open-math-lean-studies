import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

namespace CrossRay

inductive Kind where
  | oct
  | doz
deriving DecidableEq, Repr

def index : Kind → ℕ
  | .oct => 4
  | .doz => 6

def total (a : Kind) := 2 * index a

def residues (a : Kind) := [1, 2, index a - 2, index a - 1]

def coverDegree (a : Kind) : ℕ :=
  (residues a).length * total a - 2 * total a -
    ((residues a).map (Nat.gcd (total a))).sum

def ram (a : Kind) (r : ℕ) :=
   total a / Nat.gcd (total a) r

def turns (a : Kind) := (residues a).take 3

def debit (a : Kind) :=
  ((turns a).map (fun r => Nat.gcd (total a) r * (ram a r - 2))).sum

theorem data (a : Kind) :
    (residues a).sum = total a ∧
    coverDegree a = 3*index a - 2 ∧
    debit a = coverDegree a + index a ∧
    0 < index a := by
  cases a <;> decide

theorem axis (a : Kind) :
    ∀ r ∈ turns a, r = Nat.gcd (total a) r ∧
      2 ≤ ram a r ∧ r * ram a r = total a := by
  cases a <;> decide

theorem phase (a : Kind) :
    ((index a - 1) * (index a - 1)) % total a = 1 := by
  cases a <;> decide

end CrossRay
