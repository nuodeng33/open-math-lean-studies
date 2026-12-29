import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace KumData
open Finset

abbrev Pt := Fin 16
abbrev Lf := Fin 4
abbrev J := Fin 17
abbrev Vec := Pt → ℤ
abbrev Table := J → J → ℤ

def codes : Pt → Fin 8 → Pt :=
  ![![13,0,14,0,13,0,14,0],
   ![7,0,11,0,7,0,11,0],
   ![6,0,9,0,5,0,10,0],
   ![1,12,14,0,2,12,13,0],
   ![1,15,14,0,2,15,13,0],
   ![1,12,13,0,1,12,13,0],
   ![2,12,14,0,2,12,14,0],
   ![4,3,11,0,7,0,8,3],
   ![5,3,9,0,5,0,9,3],
   ![4,15,11,0,7,0,8,15],
   ![4,3,7,0,4,3,7,0],
   ![5,3,6,0,5,0,6,3],
   ![4,2,8,1,4,1,8,2],
   ![0,13,12,1,0,13,12,1],
   ![0,13,15,1,3,13,12,1],
   ![4,13,8,1,4,1,8,13]]

def sRow : Pt → Vec :=
  ![![-2,0,0,2,1,1,1,1,1,1,1,1,0,0,0,0],
   ![-2,1,1,0,0,1,1,0,0,1,1,0,2,1,1,0],
   ![-2,1,1,0,1,0,0,1,1,0,0,1,0,1,1,2],
   ![-1,0,0,1,0,1,1,2,2,1,1,0,-1,0,0,1],
   ![-1,0,0,1,0,1,1,2,2,1,1,0,1,0,0,-1],
   ![-1,0,0,1,1,0,2,1,1,0,2,1,-1,0,0,1],
   ![-1,0,0,1,1,2,0,1,1,2,0,1,-1,0,0,1],
   ![-1,0,2,-1,0,1,1,0,0,1,1,0,1,2,0,1],
   ![-1,0,2,-1,1,0,0,1,1,0,0,1,1,0,2,1],
   ![-1,0,2,1,0,1,1,0,0,1,1,0,1,2,0,-1],
   ![-1,1,1,-1,0,0,0,0,0,2,2,0,1,1,1,1],
   ![-1,1,1,-1,0,0,0,0,2,0,0,2,1,1,1,1],
   ![0,-1,-1,2,0,1,1,0,0,1,1,0,0,1,1,2],
   ![0,-1,1,0,0,1,1,2,0,1,1,2,0,-1,1,0],
   ![0,-1,1,0,1,0,2,1,1,2,0,1,0,-1,1,0],
   ![0,-1,1,2,0,1,1,0,0,1,1,0,0,-1,1,2]]

def negAt (k : Bool) (s : ℕ) : ℕ :=
  let a := s % 2
  let b := s / 2 % 2
  let c := s / 4 % 2
  let d := s / 8
  (if k then a*c+b*d else a*d+b*c) % 2

def shift (i : Pt) (j : Lf) : Pt := codes i ⟨2*j.val,by omega⟩
def special (i : Pt) (j : Lf) : Pt := codes i ⟨2*j.val+1,by omega⟩
def testMark (i : Pt) (j : Lf) (x : Pt) : ℕ :=
  negAt (decide (2 ≤ j.val)) (x.val ^^^ (shift i j).val)

def mark (i : Pt) (j : Lf) (x : Pt) : ℤ :=
  (testMark i j x : ℤ) - if x = special i j then 2 else 0

def fold (f : Pt → ℤ) := ((List.finRange 16).map f).sum
def ip (p q : Vec) := fold (fun x => p x * q x)
def pairing4 (i : Pt) (k j : Lf) : ℤ :=
  ip (mark i k) (mark i j) + if k.val / 2 = j.val / 2 then 2 else 0

set_option maxRecDepth 4400
set_option maxHeartbeats 6000000

theorem signs : ∀ i j, testMark i j (special i j) = 1 ∧
    fold (mark i j) = 4 ∧ ip (mark i j) (mark i j) = 6 := by decide +kernel

theorem common : ∀ i x,
    mark i 0 x + mark i 1 x = sRow i x ∧
    mark i 2 x + mark i 3 x = sRow i x := by decide +kernel

theorem gram : ∀ i j k, pairing4 i j k = if j = k then 8 else 4 := by
  decide +kernel

theorem units : ∀ i, fold (sRow i) = 8 ∧ ip (sRow i) (sRow i) = 16 := by
  decide +kernel

end KumData
