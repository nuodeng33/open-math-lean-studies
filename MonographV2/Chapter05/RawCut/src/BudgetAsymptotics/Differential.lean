module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Circuit
noncomputable section

open MvPolynomial
variable {σ : Type*} [Fintype σ]

abbrev Point (σ : Type*) := σ → ℝ
abbrev Param (σ : Type*) := MvPolynomial σ ℝ

def slope (f : Param σ) : Point σ →L[ℝ] ℝ :=
  ∑ j : σ, constantCoeff (pderiv j f) • ContinuousLinearMap.proj j

theorem slope_apply (f : Param σ) (v : Point σ) :
    slope f v = ∑ j : σ, f.coeff (Finsupp.single j 1) * v j := by
  rw [slope,_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change constantCoeff (pderiv j f) * v j = _
  simp only [MvPolynomial.constantCoeff_eq,coeff_pderiv,_root_.zero_apply,
    Nat.cast_zero,zero_add,mul_one]

lemma slope_add (f g : Param σ) : slope (f+g) = slope f + slope g := by
  simp [slope,add_smul,Finset.sum_add_distrib]

lemma slope_mul (f g : Param σ) :
    slope (f*g) = constantCoeff f • slope g + constantCoeff g • slope f := by
  simp only [slope,pderiv_mul,map_mul,map_add,add_smul,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

lemma slope_X (i : σ) : slope (MvPolynomial.X i) = ContinuousLinearMap.proj i := by
  classical
  rw [slope,Finset.sum_eq_single i]
  · simp [pderiv_X]
  · intro j _ ne
    simp [pderiv_X,Pi.single_eq_of_ne (Ne.symm ne)]
  · simp

lemma slope_constant (a : ℝ) : slope (MvPolynomial.C a : Param σ) = 0 := by
  simp [slope]

theorem strict_eval (f : Param σ) :
    HasStrictFDerivAt (fun x : Point σ => MvPolynomial.eval x f) (slope f) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C,slope_constant]
    exact hasStrictFDerivAt_const _ _
  | add f g hf hg =>
    simp only [map_add,slope_add]
    exact hf.add hg
  | mul_X f i h =>
    have he : HasStrictFDerivAt (fun x : Point σ => MvPolynomial.eval x (MvPolynomial.X i))
        (slope (MvPolynomial.X i)) 0 := by
      simp only [eval_X,slope_X]
      exact (ContinuousLinearMap.proj i : Point σ →L[ℝ] ℝ).hasStrictFDerivAt
    rw [slope_mul]
    simpa only [Pi.mul_def,map_mul,MvPolynomial.eval_zero] using h.mul he

variable {ι : Type*}

def coords (P : ι → Param σ) (x : Point σ) := fun j => MvPolynomial.eval x (P j)
def linearization (P : ι → Param σ) := ContinuousLinearMap.pi (fun j => slope (P j))

theorem strict_coords (P : ι → Param σ) :
    HasStrictFDerivAt (coords P) (linearization P) 0 :=
  hasStrictFDerivAt_pi'.mpr (fun j => strict_eval (P j))

end
end MultiplicationBudget.BudgetAsymptotics.Circuit
