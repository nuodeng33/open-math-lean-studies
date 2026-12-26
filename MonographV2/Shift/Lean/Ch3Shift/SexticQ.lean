module
public import Ch3Shift.SexticMod
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! The integer specialization has content two. We remove that content
before the irreducibility lift and restore the exact polynomial over ℚ. -/
@[expose] public section
namespace MultiplicationBudget.Ch3Shift
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem lift_of_preserved_degree {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (f : R[X]) (φ : R →+* S)
    (prim : f.IsPrimitive) (deg : (f.map φ).natDegree = f.natDegree)
    (irr : Irreducible (f.map φ)) : Irreducible f := by
  have ne : f ≠ 0 := by
    intro h
    exact irr.ne_zero (by rw [h,Polynomial.map_zero])
  have reflectUnit (a b : R[X]) (hab : f = a*b) (ha : IsUnit (a.map φ)) : IsUnit a := by
    have hn := irr.ne_zero
    rw [hab,Polynomial.map_mul] at hn
    have h := deg
    rw [hab,Polynomial.map_mul,natDegree_mul (left_ne_zero_of_mul hn)
      (right_ne_zero_of_mul hn),natDegree_eq_zero_of_isUnit ha] at h
    have hne := ne
    rw [hab] at hne
    rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at h
    have le : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
    have c := eq_C_of_natDegree_eq_zero (by omega : a.natDegree = 0)
    rw [c]
    apply isUnit_C.mpr
    exact (isPrimitive_iff_isUnit_of_C_dvd.mp prim) _ ⟨b,by rw [← c,←hab]⟩
  refine ⟨fun hu => irr.not_isUnit (hu.map (Polynomial.mapRingHom φ)),?_⟩
  intro a b hab
  have mul : f.map φ = a.map φ * b.map φ := by rw [hab,Polynomial.map_mul]
  exact (irr.isUnit_or_isUnit mul).imp (reflectUnit a b hab)
    (reflectUnit b a (hab.trans (mul_comm a b)))

def zpart : ℤ[X] := Ch3Shift.primitivePart X

theorem content_one : zpart.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro a ha
  have hc := (C_dvd_iff_dvd_coeff a zpart).mp ha
  have h₀ : a ∣ (416 : ℤ) := by simpa [zpart,Ch3Shift.primitivePart,coeff_X_pow,coeff_X] using hc 0
  have h₂ : a ∣ (803 : ℤ) := by simpa [zpart,Ch3Shift.primitivePart,coeff_X_pow,coeff_X] using hc 2
  apply isUnit_iff_dvd_one.mpr
  rw [show (1:ℤ) = 43*803 - 83*416 by decide]
  exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₀ _)

theorem zpart_map {K : Type*} [CommRing K] :
    zpart.map (Int.castRingHom K) = Ch3Shift.primitivePart (X : K[X]) := by
  simp [zpart, Ch3Shift.primitivePart]

theorem degree_zpart : zpart.natDegree = 6 := by
  have hm : reduced.natDegree ≤ zpart.natDegree := by
    change (Ch3Shift.primitivePart (X : F[X])).natDegree ≤ _
    rw [←zpart_map]
    exact natDegree_map_le
  rw [degree_mod] at hm
  refine le_antisymm ?_ hm
  unfold zpart Ch3Shift.primitivePart
  compute_degree!

theorem primitive_irreducible : Irreducible zpart := by
  refine lift_of_preserved_degree zpart (Int.castRingHom F) content_one ?_ ?_
  · rw [zpart_map,degree_zpart]
    exact degree_mod
  · rw [zpart_map]
    exact reduced_irreducible

theorem published_irreducible : Irreducible (published (X : ℚ[X])) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast content_one).mp primitive_irreducible
  rw [zpart_map] at h
  rw [twice]
  exact irreducible_mul_iff.mpr (Or.inr ⟨h,by
    have hu : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using hu.map (C : ℚ →+* ℚ[X])⟩)

theorem published_degree : (published (X : ℚ[X])).natDegree = 6 := by
  unfold published
  compute_degree!

theorem specialized_no_odd_root {K : Type*} [Field K] [Algebra ℚ K]
    (ho : Odd (Module.finrank ℚ K)) (x : K) : published x ≠ 0 := by
  intro hx
  have he : aeval x (published (X : ℚ[X])) = 0 := by simpa [published,map_ofNat] using hx
  have key := minpoly.Irreducible.eq_minpoly published_irreducible he
  have hd := published_degree
  rw [key,natDegree_C_mul (leadingCoeff_ne_zero.mpr published_irreducible.ne_zero)] at hd
  have hint : IsIntegral ℚ x := by
    rw [← minpoly.ne_zero_iff]
    intro h
    rw [h,natDegree_zero] at hd
    contradiction
  have dvd := minpoly.degree_dvd hint
  rw [hd] at dvd
  obtain ⟨k,hk⟩ := dvd
  obtain ⟨n,hn⟩ := ho
  omega

#print axioms lift_of_preserved_degree
#print axioms primitive_irreducible
#print axioms published_irreducible
#print axioms published_degree
#print axioms specialized_no_odd_root
end
end MultiplicationBudget.Ch3Shift
