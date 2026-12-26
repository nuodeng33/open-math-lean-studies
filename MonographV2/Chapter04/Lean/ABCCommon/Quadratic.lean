module

public import ABCCommon.Normalize

/-! The first quadratic pivot generates the full quadratic space. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

def E₁ := addRow (inputs ℝ) (X^2)
def curved (b : ℝ) := X^4 + C b*X^3
def E₂ (b : ℝ) := addRow E₁ (curved b)

lemma cap_one : Cap E₁ 2 := grow_one.cap

lemma linear_mem (hv : p.natDegree ≤ 1) : p ∈ inputs ℝ := by
  apply Submodule.mem_span_pair.mpr
  refine ⟨p.coeff 0,p.coeff 1,?_⟩
  ext i
  by_cases hi : i ≤ 1
  · interval_cases i <;> norm_num [smul_eq_C_mul]
  simp [smul_eq_C_mul,coeff_C,coeff_X,show i ≠ 0 by omega,show i ≠ 1 by omega,
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

lemma quadratic_mem (hp : p.natDegree ≤ 2) : p ∈ E₁ := by
  have hu : p-C (p.coeff 2)*X^2 ∈ inputs ℝ := by
    apply linear_mem
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_sub,coeff_C_mul,coeff_X_pow]
    by_cases h : i = 2
    · simp [h]
    simp [h,coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]
  simpa [E₁,addRow] using E₁.add_mem (oldRow hu)
    (cMul (p.coeff 2) (show X^2 ∈ E₁ from newRow _ _))

lemma two_complete (run : Grow 1 V) (hp : p ∈ V) (hd : p.natDegree = 2) :
    V = E₁ := by
  obtain ⟨F,hF,mF,dF,_⟩ := normalize_operand (W := V) hp (by omega)
  have he : F-X^2 ∈ inputs ℝ := by
    apply linear_mem
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_sub,coeff_X_pow]
    by_cases hh : j = 2
    · rw [hh,ite_eq_left rfl,show F.coeff 2 = 1 by
        have := mF.coeff_natDegree; rwa [dF,hd] at this,sub_self]
    simp [hh,coeff_eq_zero_of_natDegree_lt (show F.natDegree < j by omega)]
  have hX : (X^2 : ℝ[X]) ∈ V := by simpa using V.sub_mem hF (run.input he)
  exact le_antisymm (fun v hv => quadratic_mem (run.cap v hv)) (extendRow hX run.input)

end
end MultiplicationBudget.ABCCommon
