module

public import AResultant.Profile
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.Ring

/-! A-QUADRIC-INFINITY §2. The eighth power divides the determinant and the quotient has degree at most twenty-two. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section

namespace Pencil
variable {R : Type*} [CommRing R] (d : Pencil R)

theorem g_factor : ∀ k ≤ 5, d.c ^ ey k ∣ d.g.coeff k := by
  intro k hk
  by_cases h : k < 2
  · rw [coeff_g _ _ hk]
    interval_cases k
    · change d.c^2 ∣ C d.κ * d.c^2 * d.c.derivative
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact dvd_zero _
  rw [ey,Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _

theorem z_factor : ∀ k ≤ 6, d.c ^ dz k ∣ d.z.coeff k := by
  intro k hk
  by_cases h : k < 4
  · rw [z,shifted,coeff_add,coeff_C_mul,coeff_mul_C,coeff_f _ _ hk,coeff_g _ _ (by omega)]
    interval_cases k
    · change d.c^4 ∣ d.c.derivative * (-C d.κ * d.c^3) + C d.κ * d.c^2 * d.c.derivative * d.c
      exact ⟨0,by ring⟩
    · change d.c^3 ∣ d.c.derivative * 0 + 0 * d.c
      simp
    · change d.c^2 ∣ d.c.derivative * (-d.c*d.b) + (d.c*d.b).derivative * d.c
      exact ⟨d.b.derivative,by rw [derivative_mul];ring⟩
    change d.c^1 ∣ d.c.derivative * 0 + d.h.derivative * d.c
    simp
  rw [dz,Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _

theorem c_ne (h : d.Bounds) : d.c ≠ 0 := by
  have hc := h.c
  intro hz
  simp [hz] at hc

theorem res_factor [IsDomain R] (h : d.Bounds) (hc : IsCoprime d.c d.c.derivative) :
    d.c ^ 8 ∣ d.res :=
  divide8 d.f d.g d.c d.c.derivative (d.c_ne h) hc d.g_le d.z_factor d.g_factor

open scoped Classical
variable {K : Type*} [Field K] (p : Pencil K)

def Q := p.res / p.c ^ 8

theorem factorization (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative) :
    p.res = p.c ^ 8 * p.Q :=
  (EuclideanDomain.mul_div_cancel' (pow_ne_zero 8 (p.c_ne h)) (p.res_factor h hc)).symm

theorem degree22 (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative) : p.Q.natDegree ≤ 22 :=
  quotient_degree _ _ _ h.c (p.res_degree h) (p.factorization h hc)

end Pencil

end
end MultiplicationBudget.AResultant
