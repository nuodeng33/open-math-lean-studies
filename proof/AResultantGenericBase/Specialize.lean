module

public import AResultant.Count
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

/-! Specialization through a ring where the leading coefficient has already
been inverted. No ring homomorphism from a whole fraction field to a sampled
point is assumed. -/
@[expose] public section
namespace MultiplicationBudget.AResultant.Generic
open Polynomial
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

def mapPencil (φ : R →+* S) (p : Pencil R) : Pencil S where
  c := p.c.map φ
  a₀ := p.a₀.map φ
  a₁ := p.a₁.map φ
  a₂ := p.a₂.map φ
  b := p.b.map φ
  J := p.J.map φ
  κ := φ p.κ
  axis := φ p.axis
  mixed := φ p.mixed

theorem map_f (φ : R →+* S) (p : Pencil R) :
    p.f.map (Polynomial.mapRingHom φ) = (mapPencil φ p).f := by
  classical
  ext : 1
  apply DFunLike.ext
  intro i
  rw [coeff_map]
  by_cases hi : i ≤ 6
  · rw [p.coeff_f i hi,(mapPencil φ p).coeff_f i hi]
    interval_cases i <;> simp [mapPencil,Pencil.a]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p.f_le (by omega)),map_zero,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (mapPencil φ p).f_le (by omega))]

theorem map_g (φ : R →+* S) (p : Pencil R) :
    p.g.map (Polynomial.mapRingHom φ) = (mapPencil φ p).g := by
  classical
  ext : 1
  apply DFunLike.ext
  intro i
  rw [coeff_map]
  by_cases hi : i ≤ 5
  · rw [p.coeff_g i hi,(mapPencil φ p).coeff_g i hi]
    interval_cases i <;> simp [mapPencil,Pencil.a,Pencil.h]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p.g_le (by omega)),map_zero,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (mapPencil φ p).g_le (by omega))]

theorem map_res (φ : R →+* S) (p : Pencil R) : p.res.map φ = (mapPencil φ p).res := by
  change (Polynomial.mapRingHom φ) p.res = (mapPencil φ p).res
  rw [Pencil.res,Pencil.res,←resultant_map_map,map_f,map_g]

/-- Make the divisor monic using an explicitly supplied inverse of its leading coefficient.
The expression is a polynomial over R, not a fraction over R[X]. -/
def integralQ (r c : R[X]) (u : R) : R[X] := (C u)^8 * (r /ₘ ((C u*c)^8))

theorem map_integralQ (φ : R →+* S) (r c : R[X]) (u : R)
    (hm : (C u*c).Monic) :
    (integralQ r c u).map φ = integralQ (r.map φ) (c.map φ) (φ u) := by
  unfold integralQ
  rw [Polynomial.map_mul,Polynomial.map_pow,map_C,map_divByMonic φ (hm.pow 8),
    Polynomial.map_pow,Polynomial.map_mul,map_C]

theorem integralQ_mapPencil (φ : R →+* S) (p : Pencil R) (u : R)
    (hm : (C u*p.c).Monic) :
    (integralQ p.res p.c u).map φ =
      integralQ (mapPencil φ p).res (mapPencil φ p).c (φ u) := by
  rw [map_integralQ φ _ _ _ hm,map_res]
  rfl

variable {K : Type*} [Field K]

theorem integralQ_eq (r c q : K[X]) (u : K) (hu : u ≠ 0)
    (hm : (C u*c).Monic) (he : r = c^8*q) : integralQ r c u = q := by
  have huC : C u * C u⁻¹ = (1:K[X]) := by rw [← C_mul,mul_inv_cancel₀ hu,C_1]
  have h : r = (C u*c)^8 * ((C u⁻¹)^8*q) := by
    rw [he]
    calc
      _ = (C u*C u⁻¹)^8*(c^8*q) := by rw [huC,one_pow,one_mul]
      _ = _ := by ring
  unfold integralQ
  rw [h,mul_divByMonic_cancel_left _ (hm.pow 8)]
  calc
    _ = (C u*C u⁻¹)^8*q := by ring
    _ = _ := by rw [huC,one_pow,one_mul]

theorem integralQ_eq_Pencil (p : Pencil K) (u : K) (hu : u ≠ 0)
    (hm : (C u*p.c).Monic) (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative) :
    integralQ p.res p.c u = p.Q :=
  integralQ_eq _ _ _ _ hu hm (p.factorization h hc)

/-- Only finitely many coefficient/resultant nonvanishing tests; no hidden division.
Resultants use fixed degrees and are promoted to ordinary resultant tests only after
actual degrees have been recovered. -/
def goodProduct (q c : R[X]) : R :=
  q.coeff 22 * c.coeff 2 * resultant q c 22 2 * resultant q q.derivative 22 21 *
    resultant c c.derivative 2 1

theorem map_goodProduct (φ : R →+* S) (q c : R[X]) :
    φ (goodProduct q c) = goodProduct (q.map φ) (c.map φ) := by
  unfold goodProduct
  rw [derivative_map,derivative_map]
  simp only [map_mul,resultant_map_map,coeff_map]

theorem goodProduct_ne_zero [CharZero K] (q c : K[X])
    (hqdeg : q.natDegree = 22) (hcdeg : c.natDegree = 2)
    (hqc : IsCoprime q c) (hqsep : q.Separable) (hcsep : c.Separable) :
    goodProduct q c ≠ 0 := by
  have hq : q ≠ 0 := by intro hz; simp [hz] at hqdeg
  have hc : c ≠ 0 := by intro hz; simp [hz] at hcdeg
  have hqlead : q.coeff 22 ≠ 0 := by rw [←hqdeg,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hq
  have hclead : c.coeff 2 ≠ 0 := by rw [←hcdeg,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hc
  have hqd : q.derivative.natDegree = 21 := by rw [natDegree_derivative,hqdeg]
  have hcd : c.derivative.natDegree = 1 := by rw [natDegree_derivative,hcdeg]
  have hr1 : resultant q c 22 2 ≠ 0 := by rw [←hqdeg,←hcdeg]; exact resultant_ne_zero _ _ hqc
  have hr2 : resultant q q.derivative 22 21 ≠ 0 := by rw [←hqdeg,←hqd]; exact resultant_ne_zero _ _ hqsep
  have hr3 : resultant c c.derivative 2 1 ≠ 0 := by rw [←hcdeg,←hcd]; exact resultant_ne_zero _ _ hcsep
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hqlead hclead) hr1) hr2) hr3

/-- A good specialization proves nonzeroness in the coefficient ring, without
requiring that the specialization be injective. -/
theorem witness_nonzero_of_specialization (φ : R →+* K) [CharZero K] (q c : R[X])
    (hqdeg : (q.map φ).natDegree = 22) (hcdeg : (c.map φ).natDegree = 2)
    (hqc : IsCoprime (q.map φ) (c.map φ)) (hqsep : (q.map φ).Separable)
    (hcsep : (c.map φ).Separable) : goodProduct q c ≠ 0 := by
  intro hz
  have h := goodProduct_ne_zero _ _ hqdeg hcdeg hqc hqsep hcsep
  apply h
  rw [←map_goodProduct φ q c,hz,map_zero]

end
end MultiplicationBudget.AResultant.Generic
