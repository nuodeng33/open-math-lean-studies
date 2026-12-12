import Mathlib.Tactic

namespace MF25.ReflectionFiniteD

/-- Eliminate the shifted coordinates in the quadratic coefficient. -/
theorem quadratic_shift {R : Type*} [CommRing R] (A B k l χ : R) :
    let r := A - k
    let t := B - l
    let K := A - 2 * k
    let L := B - 2 * l
    let h := χ - A * l - B * k + 2 * k * l
    (2 * r * t - χ) - l * K - k * L = 2 * K * L - h := by
  dsimp
  ring

/-- Subtract the two higher projections without dividing by K or L. -/
theorem projection_shift {R : Type*} [CommRing R] (A B k l χ J4 J2 J1 : R) :
    let r := A - k
    let t := B - l
    let K := A - 2 * k
    let L := B - 2 * l
    let h := χ - A * l - B * k + 2 * k * l
    let π6 := J2 + (r - A) * J4
    let π5 := J1 + (t - B) * J4
    let π3 := r * J1 + t * J2 - χ * J4
    π3 - l * π6 - k * π5 = K * J1 + L * J2 - (h + k * L + l * K) * J4 := by
  dsimp
  ring

open Polynomial

/-- A positive-degree common factor forces the constant remainder to vanish.
After cancellation, coprimality forces the reduced denominator to divide Q. -/
theorem common_factor_reduction {F : Type*} [Field F] (d D g d' D' Q : F[X]) (c : F)
    (hd : d = g * d') (hD : D = g * D') (hg : g ≠ 0) (hdeg : 0 < g.natDegree)
    (hcop : IsCoprime d' D') (hdiv : D ∣ d * Q - C c) :
    c = 0 ∧ D' ∣ Q := by
  rw [hd, hD, mul_assoc] at hdiv
  have hrem : g ∣ C c := by
    have hsub := (dvd_mul_right g D').trans hdiv
    simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_right g (d' * Q)) hsub
  have hc : c = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hrem (C_ne_zero.mpr hne)
    rw [natDegree_C] at hle
    exact (not_le_of_gt hdeg) hle
  rw [hc, map_zero, sub_zero, mul_dvd_mul_iff_left hg] at hdiv
  exact ⟨hc, hcop.symm.dvd_of_dvd_mul_left hdiv⟩

/-- On the simultaneous vanishing locus, Y27 reduces to 56 k l. -/
theorem coefficient_relation {R : Type*} [CommRing R] (A B k l χ Y30 Y29 Y27 : R)
    (hA : A = 2 * k) (hB : B = 2 * l) (hχ : χ = 2 * k * l)
    (h30 : Y30 = 3 * A + 2 * k) (h29 : Y29 = 3 * B + 2 * l)
    (h27 : Y27 = 3 * χ + 2 * (A * l + B * k) +
      2 * (A * (B + l) + B * (A + k) + (A + k) * (B + l))) :
    8 * Y27 = 7 * Y30 * Y29 := by
  have reduced : Y27 = 56 * k * l := by
    rw [h27, hA, hB, hχ]
    ring
  rw [reduced, h30, h29, hA, hB]
  ring

#print axioms quadratic_shift
#print axioms projection_shift
#print axioms common_factor_reduction
#print axioms coefficient_relation

end MF25.ReflectionFiniteD
