module

public import BudgetAsymptotics.Exact

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit
open MvPolynomial (constantCoeff pderiv)
variable {ι : Type*}

abbrev Weights (ι : Type*) := Param (Option ι)
abbrev Formal (ι : Type*) := (Weights ι)[X]
abbrev Bank (ι : Type*) := Register (Weights ι)

def origin (p : Formal ι) : ℝ[X] := p.map MvPolynomial.constantCoeff

def variation (i : ι) (p : Formal ι) : ℝ[X] :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange
    (fun u => constantCoeff (pderiv (some i) u)) (by simp) p.coeff)

def fixed (p : ℝ[X]) : Formal ι := p.map MvPolynomial.C

def ε : Weights ι := MvPolynomial.X none
def knob (i : ι) : Weights ι := MvPolynomial.X (some i)

variable (i : ι) (p q : Formal ι)

lemma variation_coeff (k : ℕ) :
    (variation i p).coeff k = constantCoeff (pderiv (some i) (p.coeff k)) := rfl

lemma origin_coeff (k : ℕ) : (origin p).coeff k = constantCoeff (p.coeff k) :=
  coeff_map _ _

@[simp] lemma origin_zero : origin (0 : Formal ι) = 0 := Polynomial.map_zero _
@[simp] lemma origin_add : origin (p+q) = origin p + origin q := Polynomial.map_add _
@[simp] lemma origin_sub : origin (p-q) = origin p - origin q := Polynomial.map_sub _
@[simp] lemma origin_mul : origin (p*q) = origin p * origin q := Polynomial.map_mul _
@[simp] lemma origin_smul (a : Weights ι) :
    origin (a • p) = constantCoeff a • origin p := Polynomial.map_smul _ _

@[simp] lemma variation_zero : variation i 0 = 0 := by
  ext
  simp [variation_coeff]

@[simp] lemma variation_add : variation i (p+q) = variation i p + variation i q := by
  ext
  simp [variation_coeff]

@[simp] lemma variation_sub : variation i (p-q) = variation i p - variation i q := by
  ext
  simp [variation_coeff]

lemma variation_mul :
    variation i (p*q) = variation i p * origin q + origin p * variation i q := by
  ext
  simp only [variation_coeff,coeff_mul,coeff_add,map_sum,MvPolynomial.pderiv_mul,
    map_add,map_mul,Finset.sum_add_distrib,origin_coeff]

lemma variation_smul (a : Weights ι) :
    variation i (a • p) = constantCoeff (pderiv (some i) a) • origin p +
      constantCoeff a • variation i p := by
  ext
  simp only [variation_coeff,coeff_add,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,
    MvPolynomial.pderiv_mul,map_add,map_mul,origin_coeff]

@[simp] lemma origin_fixed (g : ℝ[X]) : origin (fixed g : Formal ι) = g := by
  ext
  simp [origin_coeff,fixed]

@[simp] lemma variation_fixed (g : ℝ[X]) : variation i (fixed g) = 0 := by
  ext
  simp [variation_coeff,fixed]

@[simp] lemma variation_eps : variation i ((ε : Weights ι) • p) = 0 := by
  classical
  rw [variation_smul,ε,MvPolynomial.pderiv_X,Pi.single_eq_of_ne (by simp)]
  simp

@[simp] lemma variation_knob [DecidableEq ι] (j : ι) :
    variation i (knob j • p) = if i=j then origin p else 0 := by
  rw [variation_smul,knob,MvPolynomial.pderiv_X]
  by_cases h : i=j
  · simp [h]
  · simp [h]

@[simp] lemma variation_sum {κ : Type*} (s : Finset κ) (f : κ → Formal ι) :
    variation i (∑ j ∈ s, f j) = ∑ j ∈ s, variation i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,variation_add,ih]

@[simp] lemma origin_sum {κ : Type*} (s : Finset κ) (f : κ → Formal ι) :
    origin (∑ j ∈ s, f j) = ∑ j ∈ s, origin (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,origin_add,ih]

lemma corrected_origin (A B : ℝ[X]) :
    origin (corrected ε (fixed A) (fixed B) p q) = A * origin p + B * origin q := by
  simp [corrected,ε]

lemma corrected_variation (A B : ℝ[X]) :
    variation i (corrected ε (fixed A) (fixed B) p q) = A * variation i p + B * variation i q := by
  simp [corrected,variation_mul]

end
end MultiplicationBudget.TaperedConstruction
