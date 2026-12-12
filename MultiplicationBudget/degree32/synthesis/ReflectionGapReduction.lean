import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic

namespace MF25.ReflectionGapReduction

open Polynomial IsLocalization
open scoped nonZeroDivisors

/-- If the first polynomial keeps its degree, so does every factor of it.
No degree condition on the second polynomial is needed. -/
theorem common_factor_constant {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    (φ : R →+* K) (A B D : R[X]) (ha : A ≠ 0)
    (hdeg : (A.map φ).natDegree = A.natDegree)
    (hcop : IsCoprime (A.map φ) (B.map φ)) (hda : D ∣ A) (hdb : D ∣ B) :
    D.natDegree = 0 := by
  have hunit := hcop.isUnit_of_dvd' (Polynomial.map_dvd φ hda) (Polynomial.map_dvd φ hdb)
  have hd := natDegree_eq_zero_of_isUnit hunit
  obtain ⟨E, rfl⟩ := hda
  rw [Polynomial.map_mul, natDegree_mul (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha)] at hdeg
  have hle := natDegree_mul_le (p := D.map φ) (q := E.map φ)
  have he : (E.map φ).natDegree ≤ E.natDegree := natDegree_map_le
  omega

private theorem primitive_dvd (P A : ℤ[X]) (hp : P.IsPrimitive)
    (hd : P.map (algebraMap ℤ ℚ) ∣ A.map (algebraMap ℤ ℚ)) : P ∣ A := by
  by_cases ha : A = 0
  · rw [ha]; exact dvd_zero _
  have hu : IsUnit (C (algebraMap ℤ ℚ A.content) : ℚ[X]) := by
    apply IsUnit.map C
    apply isUnit_iff_ne_zero.mpr
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr
      (mt content_eq_zero_iff.mp ha)
  apply dvd_trans _ A.primPart_dvd
  apply hp.dvd_of_fraction_map_dvd_fraction_map A.isPrimitive_primPart (K := ℚ)
  apply hu.dvd_mul_left.mp
  rw [← map_C, ← Polynomial.map_mul, ← A.eq_C_content_mul_primPart]
  exact hd

/-- Reduction modulo a prime certifies rational coprimality, even when B
loses degree. Excluding A = 0 is essential since natDegree 0 = 0. -/
theorem coprime_over_rat (p : ℕ) [Fact p.Prime] (A B : ℤ[X]) (ha : A ≠ 0)
    (hdeg : (A.map (Int.castRingHom (ZMod p))).natDegree = A.natDegree)
    (hcop : IsCoprime (A.map (Int.castRingHom (ZMod p))) (B.map (Int.castRingHom (ZMod p)))) :
    IsCoprime (A.map (algebraMap ℤ ℚ)) (B.map (algebraMap ℤ ℚ)) := by
  apply IsRelPrime.isCoprime
  intro D hda hdb
  have hD : D ≠ 0 := by
    rintro rfl
    exact ha ((Polynomial.map_injective _ (IsFractionRing.injective ℤ ℚ))
      ((zero_dvd_iff.mp hda).trans (Polynomial.map_zero _).symm))
  let P := (integerNormalization ℤ⁰ D).primPart
  have hp : P.IsPrimitive := isPrimitive_primPart _
  have hpd : P.map (algebraMap ℤ ℚ) ∣ D := by
    obtain ⟨⟨s, hs⟩, he⟩ := integerNormalization_map_to_map ℤ⁰ D
    rw [Subtype.coe_mk, Algebra.smul_def, Polynomial.algebraMap_apply] at he
    have hu : IsUnit (C (algebraMap ℤ ℚ s) : ℚ[X]) := by
      apply IsUnit.map C
      exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hs))
    apply hu.dvd_mul_left.mp
    rw [← he]
    exact Polynomial.map_dvd _ (primPart_dvd _)
  have hz := common_factor_constant _ A B P ha hdeg hcop
    (primitive_dvd P A hp (hpd.trans hda)) (primitive_dvd P B hp (hpd.trans hdb))
  apply isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := ℤ) hD
  change IsUnit P
  rw [eq_C_of_natDegree_eq_zero hz] at hp ⊢
  rw [isPrimitive_iff_content_eq_one, content_C, normalize_eq_one] at hp
  exact hp.map C

#print axioms common_factor_constant
#print axioms primitive_dvd
#print axioms coprime_over_rat

end MF25.ReflectionGapReduction
