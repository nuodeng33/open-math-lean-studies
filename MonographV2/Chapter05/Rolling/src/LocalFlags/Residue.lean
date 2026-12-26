module

public import ProjectiveSections.Main
public import Mathlib.RingTheory.Polynomial.Subring

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open IsLocalRing

variable {K : Type} [Field K] {B : ValuationSubring K} {f g : K[X]} {n : ℕ}

lemma in_ring (h : IntegralCoeffs B f) : (f.coeffs : Set K) ⊆ B.toSubring := by
  classical
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact h i

def lift (h : IntegralCoeffs B f) := f.toSubring B.toSubring (in_ring h)

def reducePoly (h : IntegralCoeffs B f) := (lift h).map (residue B)

lemma coeff_reduce (h : IntegralCoeffs B f) (i : ℕ) :
    (reducePoly h).coeff i = red B (f.coeff i) (h i) := by
  rw [reducePoly,coeff_map,red]
  exact congrArg (residue B) (Subtype.ext (coeff_toSubring ..))

lemma mul_lift (h : IntegralCoeffs B f) (k : IntegralCoeffs B g) :
    lift (h.mul k) = lift h*lift k := by
  apply Polynomial.map_injective B.toSubring.subtype Subtype.val_injective
  rw [Polynomial.map_mul]
  simp only [lift,map_toSubring]

lemma mul_reduce (h : IntegralCoeffs B f) (k : IntegralCoeffs B g) :
    reducePoly (h.mul k) = reducePoly h * reducePoly k := by
  rw [reducePoly,mul_lift,Polynomial.map_mul]
  rfl

lemma degree_reduce (h : Specialization.Degree B f n) :
    (reducePoly h.integral).natDegree = n ∧ reducePoly h.integral ≠ 0 := by
  have nz : (reducePoly h.integral).coeff n ≠ 0 := by
    rw [coeff_reduce,Ne,red_zero];exact h.unit
  refine ⟨le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero nz),
    fun e => nz (by rw [e,coeff_zero])⟩
  intro j hj
  rw [coeff_reduce,red_zero]
  exact h.high j hj

end
end MultiplicationBudget.LocalFlags
