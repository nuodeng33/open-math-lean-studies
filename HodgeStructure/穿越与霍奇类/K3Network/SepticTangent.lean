import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Fin

namespace Septic
variable {K : Type} [Field K] [CharZero K]

abbrev Label := Fin 7
abbrev Tab (K : Type) := Label → Label → K

def alt (P : Tab K) : Prop := ∀ i j, P i j + P j i = 0

def tangent (P Q : Tab K) : Prop :=
  ∀ i j : Label, (j.val : K) * P i j - (i.val : K) * P i j +
                 Q i (j+1) + Q j (i+1) = 0

theorem cyclic {P Q : Tab K} (h : tangent P Q) (i : Label) : Q i (i+1) = 0 := by
  linear_combination (1/2) * h i i

theorem diag {Q : Tab K} (a : alt Q) (i : Label) : Q i i = 0 := by
  linear_combination (1/2) * a i i

omit [CharZero K] in
theorem anti {Q : Tab K} (a : alt Q) {i j : Label} (h : Q i j = 0) : Q j i = 0 := by
  linear_combination a j i - h

theorem leftZero {P Q : Tab K} (h : tangent P Q) (a : alt P) (z : Q = 0) :
    P = 0 := by
  subst Q
  funext i j
  change P i j = 0
  by_cases H : i = j
  · subst j
    exact diag a i
  have ne : (j.val : K) - (i.val : K) ≠ 0 :=
    sub_ne_zero.mpr (fun eq => H (Fin.ext (Nat.cast_injective eq.symm)))
  apply (mul_eq_zero.mp ?_).resolve_left ne
  simpa [sub_mul] using h i j

/-- The independent entries retained from the evaluation at e₀+e₃. -/
structure AtVector (P Q : Tab K) : Prop where
  p0 : P 0 0 + P 3 0 = 0
  p1 : P 0 1 + P 3 1 = 0
  p2 : P 0 2 + P 3 2 = 0
  p4 : P 0 4 + P 3 4 = 0
  p5 : P 0 5 + P 3 5 = 0
  p6 : P 0 6 + P 3 6 = 0
  q0 : Q 0 0 + Q 3 0 = 0
  q1 : Q 0 1 + Q 3 1 = 0
  q2 : Q 0 2 + Q 3 2 = 0
  q5 : Q 0 5 + Q 3 5 = 0
  q6 : Q 0 6 + Q 3 6 = 0

/-- The last three entries of the flag test. -/
structure AtFlag (P : Tab K) : Prop where
  p1 : P 1 5 = 0
  p2 : P 2 5 = 0
  p4 : P 4 5 = 0

set_option maxHeartbeats 1200000 in
theorem rightZero {P Q : Tab K} (h : tangent P Q) (a : alt P) (b : alt Q)
    (v : AtVector P Q) (flag : AtFlag P) : Q = 0 := by
  have f03 : (3 : K) * P 0 3 - 0 * P 0 3 + Q 0 4 + Q 3 1 = 0 := by
    simpa using h 0 3
  have f01 : (1 : K) * P 0 1 - 0 * P 0 1 + Q 0 2 + Q 1 1 = 0 := by
    simpa using h 0 1
  have f13 : (3 : K) * P 1 3 - 1 * P 1 3 + Q 1 4 + Q 3 2 = 0 := by
    simpa using h 1 3
  have f02 : (2 : K) * P 0 2 - 0 * P 0 2 + Q 0 3 + Q 2 1 = 0 := by
    simpa using h 0 2
  have f23 : (3 : K) * P 2 3 - 2 * P 2 3 + Q 2 4 + Q 3 3 = 0 := by
    simpa using h 2 3
  have f04 : (4 : K) * P 0 4 - 0 * P 0 4 + Q 0 5 + Q 4 1 = 0 := by
    simpa using h 0 4
  have f34 : (4 : K) * P 3 4 - 3 * P 3 4 + Q 3 5 + Q 4 4 = 0 := by
    simpa using h 3 4
  have f05 : (5 : K) * P 0 5 - 0 * P 0 5 + Q 0 6 + Q 5 1 = 0 := by
    simpa using h 0 5
  have f35 : (5 : K) * P 3 5 - 3 * P 3 5 + Q 3 6 + Q 5 4 = 0 := by
    simpa using h 3 5
  have f06 : (6 : K) * P 0 6 - 0 * P 0 6 + Q 0 0 + Q 6 1 = 0 := by
    simpa using h 0 6
  have f36 : (6 : K) * P 3 6 - 3 * P 3 6 + Q 3 0 + Q 6 4 = 0 := by
    simpa using h 3 6
  have f45 : (5 : K) * P 4 5 - 4 * P 4 5 + Q 4 6 + Q 5 5 = 0 := by
    simpa using h 4 5
  have f15 : (5 : K) * P 1 5 - 1 * P 1 5 + Q 1 6 + Q 5 2 = 0 := by
    simpa using h 1 5
  have f25 : (5 : K) * P 2 5 - 2 * P 2 5 + Q 2 6 + Q 5 3 = 0 := by
    simpa using h 2 5
  have q01 : Q 0 1 = 0 := cyclic h 0
  have q12 : Q 1 2 = 0 := cyclic h 1
  have q23 : Q 2 3 = 0 := cyclic h 2
  have q34 : Q 3 4 = 0 := cyclic h 3
  have q45 : Q 4 5 = 0 := cyclic h 4
  have q56 : Q 5 6 = 0 := cyclic h 5
  have q60 : Q 6 0 = 0 := cyclic h 6
  have q06 := anti b q60
  have q30 : Q 3 0 = 0 := by linear_combination v.q0 - diag b 0
  have q03 := anti b q30
  have q31 : Q 3 1 = 0 := by linear_combination v.q1 - q01
  have q13 := anti b q31
  have q32 := anti b q23
  have q02 : Q 0 2 = 0 := by linear_combination v.q2 - q32
  have q36 : Q 3 6 = 0 := by linear_combination v.q6 - q06
  have p03 : P 0 3 = 0 := by linear_combination a 0 3 - v.p0 + diag a 0
  have q04 : Q 0 4 = 0 := by linear_combination f03 - 3*p03 - q31
  have p01 : P 0 1 = 0 := by linear_combination f01 - q02 - diag b 1
  have p13 : P 1 3 = 0 := by linear_combination a 1 3 - v.p1 + p01
  have q14 : Q 1 4 = 0 := by linear_combination f13 - 2*p13 - q32
  have p02 : P 0 2 = 0 := by
    linear_combination (1/2)*f02 - (1/2)*q03 - (1/2)*anti b q12
  have p23 : P 2 3 = 0 := by linear_combination a 2 3 - v.p2 + p02
  have q24 : Q 2 4 = 0 := by linear_combination f23 - p23 - diag b 3
  have q35 : Q 3 5 = 0 := by
    linear_combination (1/3)*f04 - (1/3)*anti b q14 + (4/3)*f34 -
      (4/3)*diag b 4 - (4/3)*v.p4 - (1/3)*v.q5
  have q05 : Q 0 5 = 0 := by linear_combination v.q5 - q35
  have p35 : P 3 5 = 0 := by
    linear_combination (1/2)*f35 - (1/2)*q36 - (1/2)*anti b q45
  have q15 : Q 1 5 = 0 := by
    linear_combination b 1 5 - f05 + q06 + 5*v.p5 - 5*p35
  have q46 : Q 4 6 = 0 := by linear_combination f45 - flag.p4 - diag b 5
  have p36 : P 3 6 = 0 := by
    linear_combination (1/3)*f36 - (1/3)*q30 - (1/3)*anti b q46
  have q16 : Q 1 6 = 0 := by
    linear_combination b 1 6 - f06 + diag b 0 + 6*v.p6 - 6*p36
  have q25 : Q 2 5 = 0 := by linear_combination b 2 5 - f15 + 4*flag.p1 + q16
  have q26 : Q 2 6 = 0 := by linear_combination f25 - 3*flag.p2 - anti b q35
  have upper : ∀ i j : Label, i < j → Q i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | assumption | exact absurd hij (by decide)
  funext i j
  change Q i j = 0
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact upper i j hlt
  · subst j
    exact diag b i
  · exact anti b (upper j i hgt)

theorem transverse {P Q : Tab K} (a : alt P) (b : alt Q)
    (h : tangent P Q) (v : AtVector P Q) (g : AtFlag P) : P = 0 ∧ Q = 0 := by
  have t := rightZero h a b v g
  exact ⟨leftZero h a t, t⟩

/-- Upper triangle only, exactly twenty-eight equations. -/
def Upper (P Q : Tab K) : Prop :=
  ∀ i j : Label, i ≤ j → (j.val : K) * P i j - (i.val : K) * P i j +
                 Q i (j+1) + Q j (i+1) = 0

omit [CharZero K] in
theorem fromUpper {P Q : Tab K} (a : alt P) (h : Upper P Q) : tangent P Q := by
  intro i j
  rcases le_total i j with hle|hge
  · exact h i j hle
  · linear_combination h j i hge + ((j.val : K) - i.val) * a i j

theorem fortyTwo {P Q : Tab K} (a : alt P) (b : alt Q)
    (h : Upper P Q) (v : AtVector P Q) (g : AtFlag P) : P = 0 ∧ Q = 0 :=
  transverse a b (fromUpper a h) v g

end Septic
