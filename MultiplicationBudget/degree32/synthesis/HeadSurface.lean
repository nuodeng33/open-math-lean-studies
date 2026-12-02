import Mathlib.Tactic

/-! Low-moment and tangent identities for the leading-plane compactification.
The semistable model and the valuative statements are classical proofs. -/
namespace MF25.HeadSurface

theorem three_head_rows {K : Type*} [CommRing K] (A B k l χ : K) :
    let d := A+k
    let f := B+l
    let b := χ+A*l+B*k
    let p := A+2*d
    let q := B+2*f
    let r := χ+2*b+2*A*f+2*B*d+2*d*f
    let m := χ+b+A*f+B*d
    6*χ=2*r+15*A*B-3*A*q-3*B*p-p*q ∧
      6*b=2*r-p*q-3*A*B ∧ 3*m=2*r-p*q+3*A*B := by
  dsimp only
  constructor
  · ring
  constructor <;> ring

theorem first_pair {K : Type*} [Field K] [CharZero K] (a b g : K)
    (hc : 15*a*b-3*a-3*b-1+g=0) (hd : 3*a*b=g-1) :
    (a-b)^2=4*(g-1)*(g-4/3) := by
  have hs : a+b=2*(g-1) := by linear_combination (-1/3:K)*hc+(5/3:K)*hd
  linear_combination (a+b+2*(g-1))*hs-(4/3:K)*hd

theorem second_pair {K : Type*} [Field K] [CharZero K] (a b g : K)
    (hc : 15*a*b-3*a-3*b-1+g=0) (hm : 3*a*b=1-g) :
    (a-b)^2=4*(1-g)*(1-4*g)/9 := by
  have hs : a+b=4*(1-g)/3 := by linear_combination (-1/3:K)*hc+(5/3:K)*hm
  linear_combination (a+b+4*(1-g)/3)*hs-(4/3:K)*hm

/-- There is no way for a pair of first transverse terms to give degree
27 after their lower linear terms cancel or have degree at most eight. -/
theorem first_jet_excluded (i j k l : ℕ) (hij : i+j≤6)
    (hk : k≤12) (hl : l≤20) (hk1 : i≤1 → k≤10) (hl1 : j≤1 → l≤18)
    (hs : k+l=27) (ht : k+j≤8 ∨ i+l≤8 ∨ k+j=i+l) : False := by
  omega

/-- The surviving universal multiplicities at the low-degree centre.
These are the ambient binary-form product, before imposing the gate flags. -/
theorem ambient_odd_splits (j i : Fin 7) (hj : 4 ≤ j.val) (hi : i.val ≤ j.val) :
    (Nat.choose j.val i.val * Nat.choose (32-j.val) (12-i.val)) % 2 = 1 ↔
      i.val=4 ∨ i.val=j.val-4 := by
  fin_cases j <;> fin_cases i <;> first | contradiction | decide | omega

#print axioms three_head_rows
#print axioms first_pair
#print axioms second_pair
#print axioms first_jet_excluded
#print axioms ambient_odd_splits
end MF25.HeadSurface
