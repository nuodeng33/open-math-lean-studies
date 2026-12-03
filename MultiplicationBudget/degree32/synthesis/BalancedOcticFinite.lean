import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

namespace MF25.BalancedOcticFinite
open Polynomial

/-- The two monic gate equations retain the scheme length before the
remaining target equations cut out a closed subscheme. -/
theorem carrier_rank_six {R : Type*} [CommRing R] [Nontrivial R]
    (f : R[X]) (hf : f.Monic) (h₂ : f.natDegree=2)
    (g : (AdjoinRoot f)[X]) (hg : g.Monic) (h₃ : g.natDegree=3) :
    Module.finrank R (AdjoinRoot g)=6 := by
  let B := (AdjoinRoot.powerBasis' hf).basis.smulTower (AdjoinRoot.powerBasis' hg).basis
  have h := Module.finrank_eq_card_basis B
  simpa [B, AdjoinRoot.powerBasis', h₂,h₃] using h

/-- The two missing-gap pivots cover every true monomial source. On either
open chart the second monic equation can be taken quadratic. -/
theorem carrier_rank_four {R : Type*} [CommRing R] [Nontrivial R]
    (f : R[X]) (hf : f.Monic) (h₂ : f.natDegree=2)
    (g : (AdjoinRoot f)[X]) (hg : g.Monic) (hg₂ : g.natDegree=2) :
    Module.finrank R (AdjoinRoot g)=4 := by
  let B := (AdjoinRoot.powerBasis' hf).basis.smulTower (AdjoinRoot.powerBasis' hg).basis
  have h := Module.finrank_eq_card_basis B
  simpa [B, AdjoinRoot.powerBasis', h₂,hg₂] using h

theorem unique_constant {K : Type*} [Field K] (j k t₁ t₂ : K)
    (hj : j ≠ 0) (h₁ : k=t₁*j) (h₂ : k=t₂*j) : t₁=t₂ := by
  exact mul_right_cancel₀ hj (h₁.symm.trans h₂)

end MF25.BalancedOcticFinite
#print axioms MF25.BalancedOcticFinite.carrier_rank_six
#print axioms MF25.BalancedOcticFinite.carrier_rank_four
#print axioms MF25.BalancedOcticFinite.unique_constant
