import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
noncomputable section
open Polynomial
namespace ImageRigidity

variable {R S : Type*} [CommRing R] [CommRing S] {r : ℕ} {C₀ : R[X]}

/-- Only these coefficients of a total class are needed. -/
structure Pure (C₀ : R[X]) (r : ℕ) : Prop where
  lower : ∀ j : ℕ, 0 < j → j < r → C₀.coeff j = 0
  detected : C₀.coeff r ≠ 0

/-- An injective pullback preserves the two coefficient tests. -/
theorem Pure.pull (h : Pure C₀ r) (p : R →+* S) (hp : Function.Injective p) :
    Pure (C₀.map p) r := by
  constructor
  · intro j hj hjr
    rw [coeff_map, h.lower j hj hjr, map_zero]
  · rw [coeff_map]
    intro hz
    exact h.detected (hp (hz.trans (map_zero p).symm))

/-- Multiplying by a normalized polynomial of smaller degree preserves the top test. -/
theorem Pure.product (h : Pure C₀ r) {B : R[X]} (hb : B.natDegree < r)
    (hn : B.coeff 0 = 1) : (C₀ * B).coeff r = C₀.coeff r := by
  rw [coeff_mul, Finset.sum_eq_single (r, 0)]
  · simp only [hn, mul_one]
  · rintro ⟨i,j⟩ hij hne
    change C₀.coeff i * B.coeff j = 0
    have he : i + j = r := Finset.mem_antidiagonal.mp hij
    have hi : i < r := by
      by_contra! h'
      exact hne (Prod.ext (by change i = r; omega) (by change j = 0; omega))
    by_cases h0 : i = 0
    · rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < j by omega), mul_zero]
    · rw [h.lower i (by omega) hi, zero_mul]
  · simp

theorem Pure.no_cancellation (h : Pure C₀ r) {B Q : R[X]} (hb : B.natDegree < r)
    (hq : Q.natDegree < r) (hn : B.coeff 0 = 1) (he : C₀ * B = Q) : False := by
  apply h.detected
  rw [← h.product hb hn, he, coeff_eq_zero_of_natDegree_lt hq]

/-- The algebraic data supplied by the simultaneous subbundle
on a proper graph. No regularity of the original intersection is assumed. -/
def FlagData (C₀ : R[X]) (r w : ℕ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (p : R →+* A), Function.Injective p ∧
    ∃ (F B Q : A[X]) (a : ℕ), 0 < a ∧
      B.natDegree + a ≤ w ∧ Q.natDegree + a ≤ r ∧ B.coeff 0 = 1 ∧
      F * B = 1 ∧ C₀.map p = F * Q

theorem Pure.no_flag (h : Pure C₀ r) {w : ℕ} (hw : w ≤ r) (flag : FlagData C₀ r w) :
    False := by
  obtain ⟨A, _, p, hp, F, B, Q, a, ha, hb, hq, hn, hi, he⟩ := flag
  apply (h.pull p hp).no_cancellation (B := B) (Q := Q) (by omega) (by omega) hn
  rw [he, mul_comm F Q, mul_assoc, hi, mul_one]

end ImageRigidity
