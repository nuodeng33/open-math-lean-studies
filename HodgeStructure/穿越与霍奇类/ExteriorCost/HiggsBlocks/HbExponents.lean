import HbNoShift

namespace HiggsBlocks

def amount (q : ℕ) (j : ℕ) : ℕ :=
  (if j = (3*q)%12 then 1 else 0) + (if j = q%12 then 1 else 0) +
    (if j = (12-q)%12 then 1 else 0) + (if j = (36-3*q)%12 then 1 else 0)

def pNeg (j : ℕ) : ℕ := if j%4 = 2 then 4 else 0
def pPos (j : ℕ) : ℕ := if j%6 = 3 then 6 else 0

def exponents (neg pos k x : ℕ) : ℤ :=
  if x < neg then -1 else if x < neg+pos ∧ x < k then 1 else 0

def per (j : ℕ) (x : ℕ) : ℤ := exponents (pNeg j) (pPos j) 8 x
def pyr (j : ℕ) (y : ℕ) : ℤ := exponents (amount 3 j) (amount 2 j) 3 y

def tally (inf : Bool) (j : ℕ) : ℕ :=
  ∑ x ∈ Finset.range 8, ∑ y ∈ Finset.range 3,
     if per j x + pyr j y = (if inf then 1 else -1) then 1 else 0

def fast (inf : Bool) (j : ℕ) : ℕ :=
  let x := pNeg j
  let y := pPos j
  let a := amount 3 j
  let b := amount 2 j
  if inf then y*(3-a-b) + (8-x-y)*b else x*(3-a-b) + (8-x-y)*a

theorem count_rows (inf : Bool) (j : Fin 12) : tally inf j.val = fast inf j.val := by
  cases inf <;> fin_cases j <;> decide

end HiggsBlocks
