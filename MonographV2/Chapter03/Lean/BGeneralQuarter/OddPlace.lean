module
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Order.Ring.Canonical

/-! A direct use of the degree formula over the integral closure. -/
@[expose] public section
namespace MF25.GeneralQuarter
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 21000

theorem odd_prime_of_odd_field_degree {R K L : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Field L]
    [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [IsFractionRing R K] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (p : Ideal R) [p.IsPrime] (ho : Odd (Module.finrank K L)) :
    ∃ q : p.primesOver (integralClosure R L),
      Odd (q.val.ramificationIdx R) ∧ Odd (q.val.inertiaDeg R) := by
  classical
  let S := integralClosure R L
  let : Module.IsTorsionFree R L := .trans_faithfulSMul R K L
  let : Module.Finite R S := IsIntegralClosure.finite R K L S
  let : Module.Free R S := IsIntegralClosure.module_free R K L S
  let : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver (S:=S) p).fintype
  have deg : (∑ q : p.primesOver S, q.val.ramificationIdx R * q.val.inertiaDeg R) =
      Module.finrank K L :=
    (Ideal.sum_ramification_inertia_eq_finrank p S).trans (IsIntegralClosure.rank R K L S)
  by_contra hn
  apply Nat.not_even_iff_odd.mpr ho
  rw [←deg,even_iff_two_dvd]
  apply Finset.dvd_sum
  intro q _
  rw [←even_iff_two_dvd]
  exact Nat.not_odd_iff_even.mp (fun h => hn ⟨q,Nat.odd_mul.mp h⟩)

#print axioms odd_prime_of_odd_field_degree
end
end MF25.GeneralQuarter
