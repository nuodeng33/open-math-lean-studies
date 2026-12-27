import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.RatFunc.AsPolynomial

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label

open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- Any common divisor of the two coefficients divides the nonzero
constant A(0), since X divides A - C (A(0)). -/
theorem linear_primitive (A : K[X]) (ha : A.eval 0 ≠ 0) :
    (C A + C X * Y : K[X][Y]).IsPrimitive := by
  intro r hr
  have hc := (C_dvd_iff_dvd_coeff _ _).mp hr
  have h₀ : r ∣ A := by simpa using hc 0
  have h₁ : r ∣ X := by simpa using hc 1
  have hd : X ∣ A - C (A.eval 0) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp
  have h : r ∣ C (A.eval 0) := by
    simpa using dvd_sub h₀ (h₁.trans hd)
  exact isUnit_of_dvd_unit h (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))

theorem linear_irreducible (A : K[X]) (ha : A.eval 0 ≠ 0) :
    Irreducible (C A + C X * Y : K[X][Y]) := by
  apply (linear_primitive A ha).irreducible_of_irreducible_map_of_injective
    (IsFractionRing.injective K[X] (RatFunc K))
  rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, map_C, RatFunc.algebraMap_X]
  apply irreducible_of_degree_eq_one
  rw [degree_add_eq_right_of_degree_lt, degree_C_mul_X RatFunc.X_ne_zero]
  rw [degree_C_mul_X RatFunc.X_ne_zero]
  exact lt_of_le_of_lt degree_C_le zero_lt_one

theorem swap_constant (A : K[X]) : Bivariate.swap (C A) = A.map C := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add]
  | monomial n a =>
    change Bivariate.swap (monomial 0 (monomial n a)) = _
    rw [Bivariate.swap_monomial_monomial]
    simp

theorem swapped_irreducible (A : K[X]) (ha : A.eval 0 ≠ 0) :
    Irreducible (A.map C + C X * Y : K[X][Y]) := by
  have hs := (MulEquiv.irreducible_iff Bivariate.swap).mpr (linear_irreducible A ha)
  rw [map_add, swap_constant, map_mul, Bivariate.swap_X, Bivariate.swap_Y, mul_comm] at hs
  exact hs

/-- Over the rational function field, A(X) + Z*X is irreducible.
Its nonzero constant coefficient suffices, without a degree bound. -/
theorem generic_label (A : K[X]) (ha : A.eval 0 ≠ 0) :
    Irreducible (A.map (algebraMap K (RatFunc K)) + C RatFunc.X * X) := by
  classical
  have hp : (A.map C + C X * Y : K[X][Y]).IsPrimitive := by
    intro r hr
    have hc := (C_dvd_iff_dvd_coeff _ _).mp hr 0
    have hd : r ∣ C (A.eval 0) := by simpa [coeff_zero_eq_eval_zero] using hc
    exact isUnit_of_dvd_unit hd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))
  have hi := (hp.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp
    (swapped_irreducible A ha)
  rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, RatFunc.algebraMap_X,
    Polynomial.map_map] at hi
  exact hi

#print axioms linear_primitive
#print axioms linear_irreducible
#print axioms swap_constant
#print axioms swapped_irreducible
#print axioms generic_label


open IntermediateField
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 40000
variable {E : Type*} [Field E] [Algebra K E] {j : E}

theorem incident_irreducible (tr : Transcendental K j) (p : K[X]) (p0 : p.eval 0≠0) :
    Irreducible (p.map (algebraMap K K⟮j⟯)+C (AdjoinSimple.gen K j)*X) := by
  let e := RatFunc.algEquivOfTranscendental j tr
  have a : ((p.map (algebraMap K (RatFunc K))+C RatFunc.X*X).mapEquiv e.toRingEquiv)=
      p.map (algebraMap K K⟮j⟯)+C (AdjoinSimple.gen K j)*X := by
    rw [mapEquiv_apply,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,Polynomial.map_map]
    have f : e.toRingEquiv.toRingHom.comp (algebraMap K (RatFunc K))=
        algebraMap K K⟮j⟯ := RingHom.ext fun x => e.commutes x
    have x : e.toRingEquiv.toRingHom RatFunc.X=AdjoinSimple.gen K j :=
      Subtype.ext (RatFunc.algEquivOfTranscendental_X j tr)
    change p.map (e.toRingEquiv.toRingHom.comp (algebraMap K (RatFunc K)))+
      C (e.toRingEquiv.toRingHom RatFunc.X)*X=_
    rw [f,x]
  rw [←a,MulEquiv.irreducible_iff]
  exact generic_label p p0

theorem no_even_root (tr : Transcendental K j)
    (odd : Odd (Module.finrank K⟮j⟯ E)) (p : K[X]) (p0 : p.eval 0≠0)
    (large : 1<p.natDegree) (even : Even p.natDegree) (x : E) :
    aeval x p+j*x≠0 := by
  intro root
  let P := p.map (algebraMap K K⟮j⟯)+C (AdjoinSimple.gen K j)*X
  have d : P.natDegree=p.natDegree := by
    have s : (C (AdjoinSimple.gen K j)*X).natDegree≤1 := by
      simpa using natDegree_C_mul_X_pow_le (AdjoinSimple.gen K j) 1
    unfold P
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_map]
    rw [natDegree_map]
    exact s.trans_lt large
  have h : aeval x P=0 := by
    unfold P
    rw [map_add,aeval_map_algebraMap,map_mul,aeval_C,aeval_X]
    exact root
  let _ : FiniteDimensional K⟮j⟯ E := .of_finrank_pos odd.pos
  have hs := minpoly.degree_dvd (show IsIntegral K⟮j⟯ x from .of_finite _ _)
  have hi : Irreducible P := incident_irreducible tr p p0
  rw [← minpoly.eq_of_irreducible hi h,mul_comm,natDegree_C_mul
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)),d] at hs
  obtain ⟨k,hk⟩ := hs
  rw [hk] at odd
  exact Nat.not_even_iff_odd.mpr odd (even.mul_right _)

#print axioms incident_irreducible
#print axioms no_even_root

section Labels
variable {ι : Type*} [CharZero E]

def others (y : ι → E) (i : ι) := IntermediateField.adjoin ℚ (y '' {i}ᶜ)

theorem belongs {y : ι → E} {i j : ι} (h : j≠i) : y j ∈ others y i :=
  IntermediateField.subset_adjoin ℚ _ ⟨j,h,rfl⟩

theorem generated (y : ι → E) (i : ι) :
    IntermediateField.restrictScalars ℚ ((others y i)⟮y i⟯)=
      IntermediateField.adjoin ℚ (Set.range y) := by
  rw [restrictScalars_adjoin_eq_sup,others,←IntermediateField.adjoin_union]
  have h : y '' {i}ᶜ ∪ {y i}=Set.range y := by
    ext z
    constructor
    · rintro (⟨j,_,rfl⟩|rfl)
      · exact ⟨j,rfl⟩
      exact ⟨i,rfl⟩
    rintro ⟨j,rfl⟩
    rcases eq_or_ne j i with rfl|e
    · exact .inr rfl
    exact .inl ⟨_,e,rfl⟩
  rw [h]

theorem no_label_root (y : ι → E) (i : ι) (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E))
    (p : Polynomial (others y i)) (p0 : p.eval 0≠0)
    (large : 1<p.natDegree) (even : Even p.natDegree) (x : E) :
    aeval x p+y i*x≠0 := by
  have tr : Transcendental (others y i) (y i) :=
    IntermediateField.transcendental_adjoin_iff.mpr
      (hy.transcendental_adjoin (s:={i}ᶜ) (by simp))
  rw [←generated y i] at ho
  exact no_even_root tr ho p p0 large even x

#print axioms belongs
#print axioms generated
#print axioms no_label_root
end Labels
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
