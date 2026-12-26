module
public import Ch3Shift.SexticQ

/-! Irreducibility after a degree-preserving specialization.
Nonconstant content is permitted in the parameter ring. -/
@[expose] public section
namespace MultiplicationBudget.Ch3Shift
open Polynomial
noncomputable section
set_option maxHeartbeats 1000000
variable {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

theorem lift_to_fraction {S : Type*} [Field S] (p : R[X]) (φ : R →+* S)
    (deg : (p.map φ).natDegree = p.natDegree) (hi : Irreducible (p.map φ)) :
    Irreducible (p.map (algebraMap R K)) := by
  let : NormalizedGCDMonoid R := Nonempty.some inferInstance
  have hp : p.map φ = C (φ p.content) * p.primPart.map φ := by
    conv_lhs => rw [p.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
  have hk : p.map (algebraMap R K) =
      C (algebraMap R K p.content) * p.primPart.map (algebraMap R K) := by
    conv_lhs => rw [p.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
  have hc : φ p.content ≠ 0 := by
    intro h
    exact hi.ne_zero (by rw [hp, h, C_0, zero_mul])
  have hu : IsUnit (C (φ p.content)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  rw [hp, irreducible_mul_iff] at hi
  have hi' : Irreducible (p.primPart.map φ) :=
    hi.elim (fun h => (h.1.not_isUnit hu).elim) And.left
  rw [hp,natDegree_C_mul hc] at deg
  have hg := lift_of_preserved_degree p.primPart φ p.isPrimitive_primPart
    (deg.trans p.natDegree_primPart.symm) hi'
  rw [hk,irreducible_mul_iff]
  refine Or.inr ⟨(p.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map).mp hg,
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  intro h
  have hz := (IsFractionRing.injective R K) (h.trans (map_zero (algebraMap R K)).symm)
  exact hc (by rw [hz,map_zero])

theorem sextic_specializes (p : R[X]) (φ : R →+* ℚ) (cap : p.natDegree ≤ 6)
    (spec : p.map φ = published (X : ℚ[X])) :
    (p.map (algebraMap R K)).natDegree = 6 ∧ Irreducible (p.map (algebraMap R K)) := by
  have low : (p.map φ).natDegree ≤ p.natDegree := natDegree_map_le
  rw [spec,published_degree] at low
  have deg := le_antisymm cap low
  constructor
  · rw [natDegree_map_eq_of_injective (IsFractionRing.injective R K),deg]
  · apply lift_to_fraction K p φ
    · rw [deg,spec,published_degree]
    · rw [spec]
      exact published_irreducible

theorem root_degree_six {E : Type*} [Field E] [Algebra K E] (f : K[X])
    (hd : f.natDegree = 6) (hi : Irreducible f) {t : E} (he : aeval t f = 0) :
    6 ∣ Module.finrank K E := by
  have key := minpoly.Irreducible.eq_minpoly hi he
  rw [key,natDegree_C_mul (leadingCoeff_ne_zero.mpr hi.ne_zero)] at hd
  have hint : IsIntegral K t := by
    rw [←minpoly.ne_zero_iff]
    intro h
    rw [h,natDegree_zero] at hd
    contradiction
  rw [← hd]
  exact minpoly.degree_dvd hint

theorem generic_no_odd_root {E : Type*} [Field E] [Algebra K E] (p : R[X]) (φ : R →+* ℚ)
    (cap : p.natDegree ≤ 6) (spec : p.map φ = published (X : ℚ[X]))
    (ho : Odd (Module.finrank K E)) (t : E) :
    aeval t (p.map (algebraMap R K)) ≠ 0 := by
  intro ht
  obtain ⟨hd,hi⟩ := sextic_specializes K p φ cap spec
  obtain ⟨k,hk⟩ := root_degree_six K _ hd hi ht
  obtain ⟨n,hn⟩ := ho
  omega

#print axioms lift_to_fraction
#print axioms sextic_specializes
#print axioms root_degree_six
#print axioms generic_no_odd_root
end
end MultiplicationBudget.Ch3Shift
