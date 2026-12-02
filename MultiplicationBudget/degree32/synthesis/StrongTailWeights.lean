import Mathlib.Tactic
import Mathlib.Tactic.NormNum

namespace MF25.StrongTailWeights

/-- Uniform termwise estimates at the two endpoints of the interval of weights. -/
theorem sixth (d l a i j k : ℕ) (ord : i+j+k ≤ 2)
    (wt : 4*d+7*l+3*a+8*i+10*j+11*k ≤ 26)
    (par : (l+a+k)%2=0) :
    2*d+3*l+4*j+5*k+4*i ≤ 12 ∧
    d+2*l+3*j+3*k+3*i ≤ 9 := by
  have hl : l ≤ 3 := by omega
  have hk : k ≤ 2 := by omega
  interval_cases l <;> interval_cases k <;> omega

theorem ninth (d l a i j k : ℕ) (ord : i+j+k ≤ 2)
    (wt : 4*d+7*l+3*a+8*i+10*j+11*k ≤ 23)
    (par : (l+a+k)%2=1) :
    2*d+3*l+4*j+5*k+4*i ≤ 11 ∧
    d+2*l+3*j+3*k+2*i ≤ 6 := by omega

theorem sixth_constant_column (d l a j k : ℕ) (ord : j+k ≤ 1)
    (wt : 4*d+7*l+3*a+10*j+11*k ≤ 14) (par : (l+a+k)%2=0) :
    2*d+3*l+4*j+5*k ≤ 6 ∧ d+2*l+3*j+3*k ≤ 4 := by
  have hl : l ≤ 2 := by omega
  have hk : k ≤ 1 := by omega
  interval_cases l <;> interval_cases k <;> omega

/-- At the eleventh slot every term other than the three strong odd factors
vanishes after division by the physical scale δ³ when δ ≫ Q^(3/2). -/
theorem eleventh (d l a : ℕ) (wt : 4*d+7*l+3*a ≤ 21)
    (par : (l+a)%2=1) (exception : ¬(d=0 ∧ l=3 ∧ a=0)) :
    l<3 ∧ 2*d+3*l ≤ 9 := by
  have hl : l ≤ 3 := by omega
  interval_cases l <;> omega

theorem surviving_coefficient {K : Type*} [Field K] [CharZero K] :
    2*(-3/8:K)*(-5/4)-(-3/8)*(-5)+1/8 ≠ 0 := by norm_num

#print axioms sixth
#print axioms ninth
#print axioms sixth_constant_column
#print axioms eleventh
#print axioms surviving_coefficient
end MF25.StrongTailWeights
