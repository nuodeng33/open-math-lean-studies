import ProbePair
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Positivity

noncomputable section
namespace ThreeTests
open Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def special (a b : ι) (i : ι) : ℂ :=
  if i = a then 1 else if i = b then Complex.I else 0

def third (a b : ι) : Sq ι :=
  1 + vecMulVec (fun _ => 1) (fun _ => 1) +
    vecMulVec (star (special a b)) (special a b)

def second (w : ι → ℕ) : Sq ι := diagonal (fun i => (w i : ℂ) + 1)

omit [Fintype ι] in
theorem thirdPositive (a b : ι) : (third a b).PosDef := by
  have h := (Matrix.PosDef.one : (1:Sq ι).PosDef).add_posSemidef
    (Matrix.posSemidef_vecMulVec_star_self (fun _ : ι => (1:ℂ)))
  have hh := h.add_posSemidef (posSemidef_vecMulVec_star_self (special a b))
  simpa [third,Pi.star_def] using hh

omit [Fintype ι] in
theorem secondPositive (w : ι → ℕ) : (second w).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

omit [Fintype ι] in
theorem pairEdge {a b : ι} (hab : a ≠ b) :
    third a b a b = 1+Complex.I ∧ third a b b a = 1-Complex.I := by
  simp [third,special,vecMulVec,hab,hab.symm,sub_eq_add_neg]

omit [Fintype ι] in
theorem fromOther {a b x : ι} (h1 : x ≠ a) (h2 : x ≠ b) {j : ι} (hx : x ≠ j) :
    third a b x j = 1 ∧ third a b j x = 1 := by
  simp [third,special,vecMulVec,h1,h2,hx,hx.symm]

end ThreeTests
