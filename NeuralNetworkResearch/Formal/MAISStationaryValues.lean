import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Stationary values of polynomial quotients

The stationary equations force the differential of the value coordinate to
vanish in every prime component where the denominator is invertible.
-/

open scoped TensorProduct
open scoped IntermediateField.algebraAdjoinAdjoin
open Set MvPolynomial

namespace MAIS.StationaryValues

noncomputable section

universe u

/-- A field element with zero universal differential is algebraic over a
characteristic-zero base. A transcendental element would occur in a
transcendence basis, where its differential is a free generator. -/
theorem isAlgebraic_of_differential_eq_zero {K L : Type u} [Field K] [Field L]
    [CharZero K] [Algebra K L] {z : L} (hz : KaehlerDifferential.D K L z = 0) :
    IsAlgebraic K z := by
  classical
  by_contra h
  letI : Subsingleton ({z} : Set L) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  have hsingle : AlgebraicIndepOn K id ({z} : Set L) :=
    (algebraicIndependent_singleton_iff (x := fun s : ({z} : Set L) => (s : L))
      (⟨z, by simp⟩ : ({z} : Set L))).2 h
  obtain ⟨s, hsub, hs⟩ := exists_isTranscendenceBasis_superset hsingle
  let i : s := ⟨z, hsub (by simp)⟩
  let xs : s → L := Subtype.val
  let A := MvPolynomial s K
  let P := Algebra.adjoin K (Set.range xs)
  let F := IntermediateField.adjoin K (Set.range xs)
  let e : A ≃ₐ[K] P := hs.1.aevalEquiv
  letI : Algebra A F := ((algebraMap P F).comp e.toRingHom).toAlgebra
  letI : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  letI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  have hA (f : A) : algebraMap A L f = aeval xs f := by
    change (e f : L) = aeval xs f
    exact hs.1.algebraMap_aevalEquiv f
  letI : IsScalarTower K A L := IsScalarTower.of_algebraMap_eq fun k => by
    rw [hA, MvPolynomial.algebraMap_eq, aeval_C]
  haveI : IsFractionRing A F :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv
      (R := P) (S := F) e.symm.toRingEquiv).1 inferInstance
  haveI : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization
    (nonZeroDivisors A)
  haveI : Algebra.IsAlgebraic F L := hs.isAlgebraic_field
  haveI : CharZero F := Algebra.charZero_of_charZero K F
  haveI : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  haveI : Algebra.FormallyEtale A L := Algebra.FormallyEtale.comp A F L
  have hX : algebraMap A L (X i) = z := by rw [hA, aeval_X]
  have hzero : (1 : L) ⊗ₜ[A] KaehlerDifferential.D K A (X i) = 0 := by
    rw [← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      hX, hz, map_zero]
  let l : Ω[A⁄K] →ₗ[A] L :=
    (Algebra.linearMap A L).comp (pderiv i).liftKaehlerDifferential
  have hl : (pderiv i).liftKaehlerDifferential (KaehlerDifferential.D K A (X i)) = 1 :=
    (Derivation.liftKaehlerDifferential_comp_D (pderiv i) (X i : A)).trans (pderiv_X_self i)
  have hm : LinearMap.liftBaseChange L l ((1 : L) ⊗ₜ[A] KaehlerDifferential.D K A (X i)) = 1 := by
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    exact (congrArg (algebraMap A L) hl).trans (map_one _)
  rw [hzero, map_zero] at hm
  exact zero_ne_one hm

private theorem differential_aeval {K L : Type u} [Field K] [Field L] [Algebra K L]
    {ι : Type u} [Fintype ι] (x : ι → L) (f : MvPolynomial ι K) :
    KaehlerDifferential.D K L (aeval x f) =
      ∑ i, aeval x (pderiv i f) • KaehlerDifferential.D K L (x i) := by
  classical
  let d := KaehlerDifferential.D K L
  change d (aeval x f) = _
  induction f using MvPolynomial.induction_on with
  | C k => simp [d, Derivation.map_algebraMap]
  | add f g hf hg =>
    simp only [map_add, hf, hg, add_smul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    rw [map_mul, aeval_X, Derivation.leibniz, hf]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_smul, Finset.sum_add_distrib,
      ← smul_smul, ← Finset.smul_sum, mul_comm (aeval x (pderiv _ f)) (x j)]
    have hsingle : (∑ i, aeval x (pderiv i (X j : MvPolynomial ι K)) • d (x i)) = d (x j) := by
      refine (Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)).trans ?_
      · simp [pderiv_X_of_ne hij.symm]
      · simp
    rw [hsingle, add_comm]

private theorem isAlgebraic_of_stationary {K L : Type u} [Field K] [Field L]
    [CharZero K] [Algebra K L] {ι : Type u} [Fintype ι]
    {N D : MvPolynomial ι K} {x : ι → L} {z : L} (hd : aeval x D ≠ 0)
    (hval : aeval x N = z * aeval x D)
    (hderiv : ∀ i, aeval x (pderiv i N) = z * aeval x (pderiv i D)) :
    IsAlgebraic K z := by
  let d := KaehlerDifferential.D K L
  have h := congrArg d hval
  change KaehlerDifferential.D K L (aeval x N) =
    KaehlerDifferential.D K L (z * aeval x D) at h
  rw [Derivation.leibniz, differential_aeval, differential_aeval, Finset.smul_sum] at h
  simp only [hderiv, mul_smul] at h
  apply isAlgebraic_of_differential_eq_zero
  apply (smul_eq_zero_iff_right hd).1
  exact add_eq_left.mp h.symm

abbrev StationaryRing (ι K : Type u) [CommSemiring K] := MvPolynomial (ι ⊕ Fin 2) K

/-- The variable used for the value of the quotient. The other auxiliary
variable provides the inverse of the denominator. -/
def valueVariable {ι K : Type u} [CommSemiring K] : StationaryRing ι K := X (Sum.inr 0)

private def inverseVariable {ι K : Type u} [CommSemiring K] : StationaryRing ι K := X (Sum.inr 1)

/-- The polynomial equations for a stationary value, including the inverse
equation that excludes all zero denominators. -/
def stationaryIdeal {K ι : Type u} [Field K] (N D : MvPolynomial ι K) :
    Ideal (StationaryRing ι K) :=
  Ideal.span (insert (inverseVariable * rename Sum.inl D - 1)
    (insert (rename Sum.inl N - valueVariable * rename Sum.inl D)
      (Set.range fun i => rename Sum.inl (pderiv i N) - valueVariable * rename Sum.inl (pderiv i D))))

private theorem prime_component_has_annihilator {K ι : Type u} [Field K] [CharZero K]
    [Fintype ι] (N D : MvPolynomial ι K) (P : Ideal (StationaryRing ι K))
    [P.IsPrime] (hP : stationaryIdeal N D ≤ P) :
    ∃ f : Polynomial K, f ≠ 0 ∧ Polynomial.aeval (valueVariable : StationaryRing ι K) f ∈ P := by
  let A := StationaryRing ι K
  let F := FractionRing (A ⧸ P)
  let e : A →ₐ[K] F := (IsScalarTower.toAlgHom K (A ⧸ P) F).comp (Ideal.Quotient.mkₐ K P)
  let x : ι → F := fun i => e (X (Sum.inl i))
  let z : F := e valueVariable
  have he (f : A) : e f = 0 ↔ f ∈ P := by
    change algebraMap (A ⧸ P) F (Ideal.Quotient.mk P f) = 0 ↔ f ∈ P
    exact (map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ P) F)).trans
      Ideal.Quotient.eq_zero_iff_mem
  have hrename (f : MvPolynomial ι K) : e (rename Sum.inl f) = aeval x f := by
    have hef : e = aeval (fun j => e (X j)) :=
      MvPolynomial.algHom_ext fun j => (aeval_X (R := K) (fun j => e (X j)) j).symm
    rw [hef, aeval_rename]
    rfl
  have hinv : e inverseVariable * aeval x D = 1 := by
    apply sub_eq_zero.mp
    rw [← hrename, ← map_mul, ← map_one e, ← map_sub]
    exact (he _).2 (hP (Ideal.subset_span (Set.mem_insert _ _)))
  have hval : aeval x N = z * aeval x D := by
    apply sub_eq_zero.mp
    rw [← hrename, ← hrename]
    change e (rename Sum.inl N) - e valueVariable * e (rename Sum.inl D) = 0
    rw [← map_mul, ← map_sub]
    exact (he _).2 (hP (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hderiv (i : ι) : aeval x (pderiv i N) = z * aeval x (pderiv i D) := by
    apply sub_eq_zero.mp
    rw [← hrename, ← hrename]
    change e (rename Sum.inl (pderiv i N)) - e valueVariable * e (rename Sum.inl (pderiv i D)) = 0
    rw [← map_mul, ← map_sub]
    exact (he _).2 (hP (Ideal.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self i)))))
  have hd : aeval x D ≠ 0 := by intro h; rw [h, mul_zero] at hinv; exact zero_ne_one hinv
  obtain ⟨f, hne, hf⟩ := isAlgebraic_of_stationary hd hval hderiv
  exact ⟨f, hne, (he _).1 (by simpa only [Polynomial.aeval_algHom_apply, z] using hf)⟩

/-- The elimination ideal in the value variable contains a nonzero
univariate polynomial. The proof uses one annihilator per minimal prime,
so it also applies to positive-dimensional stationary components. -/
theorem exists_elimination_polynomial {K ι : Type u} [Field K] [CharZero K]
    [Fintype ι] (N D : MvPolynomial ι K) :
    ∃ f : Polynomial K, f ≠ 0 ∧
      Polynomial.aeval (valueVariable : StationaryRing ι K) f ∈ stationaryIdeal N D := by
  classical
  let I := stationaryIdeal N D
  let Ps := {P : Ideal (StationaryRing ι K) // P ∈ I.minimalPrimes}
  letI : Fintype Ps := (Ideal.finite_minimalPrimes_of_isNoetherianRing (StationaryRing ι K) I).fintype
  have hpoly (P : Ps) : ∃ f : Polynomial K, f ≠ 0 ∧
      Polynomial.aeval (valueVariable : StationaryRing ι K) f ∈ P.val := by
    letI : P.val.IsPrime := Ideal.minimalPrimes_isPrime P.property
    exact prime_component_has_annihilator N D P.val P.property.1.2
  choose f hf₀ hfP using hpoly
  let p : Polynomial K := ∏ P, f P
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun P _ => hf₀ P)
  have hrad : Polynomial.aeval (valueVariable : StationaryRing ι K) p ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro P hP
    letI : P.IsPrime := Ideal.minimalPrimes_isPrime hP
    unfold p
    rw [map_prod, Ideal.IsPrime.prod_mem_iff]
    exact ⟨⟨P, hP⟩, Finset.mem_univ _, hfP ⟨P, hP⟩⟩
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
  exact ⟨p ^ n, pow_ne_zero _ hp, by rwa [map_pow]⟩

/-- Every stationary value in an extension field is a root of a common
nonzero polynomial over the original coefficient field. -/
theorem stationary_values_have_polynomial_over_extension {K L ι : Type u} [Field K] [Field L]
    [CharZero K] [Algebra K L] [Fintype ι] (N D : MvPolynomial ι K) :
    ∃ f : Polynomial K, f ≠ 0 ∧ ∀ (x : ι → L) (z : L),
      aeval x D ≠ 0 → aeval x N = z * aeval x D →
      (∀ i, aeval x (pderiv i N) = z * aeval x (pderiv i D)) →
      Polynomial.aeval z f = 0 := by
  obtain ⟨f, hne, hf⟩ := exists_elimination_polynomial N D
  refine ⟨f, hne, fun x z hd hv hs => ?_⟩
  let y : ι ⊕ Fin 2 → L := Sum.elim x (fun i => if i = 0 then z else (aeval x D)⁻¹)
  let e : StationaryRing ι K →ₐ[K] L := aeval y
  have hD : e (rename Sum.inl D) = aeval x D := aeval_rename _ _ _
  have hZ : e valueVariable = z := by simp [e, y, valueVariable]
  have hW : e inverseVariable = (aeval x D)⁻¹ := by simp [e, y, inverseVariable]
  have hle : stationaryIdeal N D ≤ RingHom.ker e.toRingHom := by
    apply Ideal.span_le.mpr
    intro a ha
    change e a = 0
    rcases ha with h | h
    · change a = _ at h
      rw [h, map_sub, map_mul, map_one, hD, hW, inv_mul_cancel₀ hd, sub_self]
    · rcases h with h | ⟨i, hi⟩
      · change a = _ at h
        rw [h, map_sub, map_mul, hD, hZ, show e (rename Sum.inl N) = aeval x N from aeval_rename _ _ _, hv, sub_self]
      · rw [← hi, map_sub, map_mul, hZ]
        change aeval y (rename Sum.inl (pderiv i N)) -
          z * aeval y (rename Sum.inl (pderiv i D)) = 0
        rw [aeval_rename, aeval_rename]
        exact sub_eq_zero.mpr (hs i)
  have hz : e (Polynomial.aeval (valueVariable : StationaryRing ι K) f) = 0 := hle hf
  rw [← Polynomial.aeval_algHom_apply, hZ] at hz
  exact hz

/-- The same root condition expressed using evaluation in the base field. -/
theorem stationary_values_have_polynomial {K ι : Type u} [Field K] [CharZero K]
    [Fintype ι] (N D : MvPolynomial ι K) :
    ∃ f : Polynomial K, f ≠ 0 ∧ ∀ (x : ι → K) (z : K),
      aeval x D ≠ 0 → aeval x N = z * aeval x D →
      (∀ i, aeval x (pderiv i N) = z * aeval x (pderiv i D)) →
      f.eval z = 0 := by
  simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
    (stationary_values_have_polynomial_over_extension (L := K) N D)

end

#print axioms MAIS.StationaryValues.isAlgebraic_of_differential_eq_zero
#print axioms MAIS.StationaryValues.exists_elimination_polynomial
#print axioms MAIS.StationaryValues.stationary_values_have_polynomial_over_extension
#print axioms MAIS.StationaryValues.stationary_values_have_polynomial

end MAIS.StationaryValues
