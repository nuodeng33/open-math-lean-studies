module

public import AQuadric.Residues
public import Mathlib.Tactic.IntervalCases

/-! A-QUADRIC-INFINITY. The coefficient of X to the negative first in eR/S, including the free eleventh label. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜)
    {q : 𝕜[X]}

def crossQ := (d.four*d.residuePart) /ₘ d.target

lemma cross_cap : d.crossQ.natDegree ≤ 3 := by
  rw [crossQ,natDegree_divByMonic _ d.target_top.1,d.target_top.2]
  have h : (d.four*d.residuePart).natDegree ≤ 4+(16-1) :=
    natDegree_mul_le.trans (Nat.add_le_add d.four_top.2.le (series_cap ..))
  omega

lemma expand_three (hq : q.natDegree ≤ 3) :
    q = C (q.coeff 0)+C (q.coeff 1)*X^1+C (q.coeff 2)*X^2+C (q.coeff 3)*X^3 := by
  ext i
  by_cases h : i ≤ 3
  · interval_cases i <;> norm_num [coeff_X_pow]
  simp [coeff_C,coeff_X_pow,coeff_X,show i ≠ 0 by omega,show i ≠ 1 by omega,
    show i ≠ 2 by omega,show i ≠ 3 by omega,
    coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega)]

lemma cross_mul (i : ℕ) (h : 3 ≤ i) :
    (d.target*d.crossQ).coeff i = d.crossQ.coeff 0*d.target.coeff i +
      d.crossQ.coeff 1*d.target.coeff (i-1) + d.crossQ.coeff 2*d.target.coeff (i-2) +
      d.crossQ.coeff 3*d.target.coeff (i-3) := by
  have he : d.target*d.crossQ = C (d.crossQ.coeff 0)*d.target +
      C (d.crossQ.coeff 1)*(d.target*X^1) + C (d.crossQ.coeff 2)*(d.target*X^2) +
      C (d.crossQ.coeff 3)*(d.target*X^3) := by
    linear_combination d.target * expand_three d.cross_cap
  rw [he]
  simp only [coeff_add,coeff_C_mul,coeff_mul_X_pow',ite_eq_left h,
    ite_eq_left (show 1 ≤ i by omega),ite_eq_left (show 2 ≤ i by omega)]

lemma cross_num :
    d.four*d.residuePart = d.residuePart*X^4 + C d.a*(d.residuePart*X^2) +
      C d.b*(d.residuePart*X^1) := by unfold four;ring

lemma cross_top :
    d.crossQ.coeff 3 = d.R 15 ∧
    d.crossQ.coeff 2 = d.R 14 ∧
    d.crossQ.coeff 1 = d.R 13 + d.a*d.R 15-d.R 15*d.S 14 := by
  have eq (i : ℕ) (h : 16 ≤ i) :=
    above (d.four*d.residuePart) d.target_top.1 d.target_top.2 (by decide) i h
  have h₁ := eq 19 (by decide)
  have h₂ := eq 18 (by decide)
  have h₃ := eq 17 (by decide)
  rw [←crossQ,d.cross_mul _ (by decide),d.cross_num] at h₁ h₂ h₃
  norm_num [residuePart,target,series_get,coeff_mul_X_pow',coeff_mul_X] at h₁ h₂ h₃
  exact ⟨h₁.symm,h₂.symm,by linear_combination -h₃+d.S 14*h₁⟩

theorem cross_residue :
    ((d.four*d.residuePart) %ₘ d.target).coeff 15 = d.A := by
  rw [modByMonic_eq_sub_mul_div,←crossQ,coeff_sub,d.cross_mul _ (by decide),d.cross_num,
    d.cross_top.1,d.cross_top.2.1,d.cross_top.2.2]
  norm_num [residuePart,target,series_get,coeff_mul_X_pow',coeff_mul_X,A]
  ring

end Input

end
end MultiplicationBudget.AQuadric
