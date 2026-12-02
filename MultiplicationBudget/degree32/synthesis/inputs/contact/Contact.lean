import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic and real-variable lemmas for the fourfold and double contact slice.
The full normalization and the circuit-density equivalence are proved in the report. -/
namespace MF25Contact
open Set

noncomputable section

def baseNumerator (x : ℝ) : ℝ :=
  x^32 - 1240*x^4 + 6944*x^2 - 8960*x + 3255

def baseQuotient (x : ℝ) : ℝ :=
    3255 + 4060*x + 3654*x^2 + 3276*x^3 +
    2925*x^4 + 2600*x^5 + 2300*x^6 + 2024*x^7 +
    1771*x^8 + 1540*x^9 + 1330*x^10 + 1140*x^11 +
    969*x^12 + 816*x^13 + 680*x^14 + 560*x^15 +
    455*x^16 + 364*x^17 + 286*x^18 + 220*x^19 +
    165*x^20 + 120*x^21 + 84*x^22 + 56*x^23 +
    35*x^24 + 20*x^25 + 10*x^26 + 4*x^27 +
    x^28

theorem base_factor (x : ℝ) :
    (x-1)^4 * baseQuotient x = baseNumerator x := by
  unfold baseQuotient baseNumerator
  ring

theorem base_positive_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < baseQuotient x := by
  unfold baseQuotient
  positivity

theorem base_positive (x : ℝ) : 0 < baseQuotient x := by
  by_cases hx : 0 ≤ x
  · exact base_positive_nonneg hx
  · have hneg : x < 0 := lt_of_not_ge hx
    have ht := base_positive_nonneg (show 0 ≤ -x by linarith)
    have hnum : 0 ≤ baseNumerator (-x) := by
      rw [← base_factor]
      exact mul_nonneg (by positivity) ht.le
    have hid : baseNumerator x = baseNumerator (-x) - 17920*x := by
      unfold baseNumerator
      ring
    have hp : 0 < (x-1)^4 * baseQuotient x := by
      rw [base_factor, hid]
      linarith
    by_contra h
    exact (not_le_of_gt hp) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h))

/-- Matching through order three leaves one quartic coefficient to remove x³. -/
theorem osculating_identity (x a t₀ t₁ t₂ t₃ c d : ℝ) (h : t₃ = 4*a*c) :
    t₀ + t₁*(x-a) + t₂*(x-a)^2 + t₃*(x-a)^3 + (x-a)^4*d =
    (t₀-a*t₁+a^2*t₂-a^3*t₃+a^4*c) +
    (t₁-2*a*t₂+3*a^2*t₃-4*a^3*c)*x +
    (t₂-3*a*t₃+6*a^2*c)*x^2 + c*x^4 + (x-a)^4*(d-c) := by
  rw [h]
  ring

/-- The continuous-minimum part of the argument, once coercivity supplies the minima. -/
theorem min_crossing {v : ℝ → ℝ → ℝ} {m : ℝ → ℝ}
    (hm : ContinuousOn m (Icc 0 1)) (h₀ : m 0 ≤ 0) (h₁ : 0 ≤ m 1)
    (ha : ∀ s ∈ Icc (0:ℝ) 1, ∃ y, v s y = m s ∧ ∀ z, m s ≤ v s z) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ y, v s y = 0 ∧ ∀ z, 0 ≤ v s z := by
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hm
    (show (0:ℝ) ∈ Icc (m 0) (m 1) from ⟨h₀,h₁⟩)
  obtain ⟨y,hy,hz⟩ := ha s hs
  exact ⟨s, hs, y, hy.trans he, fun z => he ▸ hz z⟩

/-- Integer-polynomial division by x⁴(x−1)², simultaneously for all powers. -/
def quotientTail {K : Type*} [CommRing K] (x : K) : ℕ → K
  | 0 => 0
  | n+1 => x * quotientTail x n + n

theorem power_remainder {K : Type*} [CommRing K] (x : K) (n : ℕ) :
    x^(n+4) = x^4 * (1+(n:K)*(x-1)) + x^4*(x-1)^2 * quotientTail x n := by
  induction n with
  | zero => simp [quotientTail]
  | succ n ih =>
    rw [show n+1+4 = (n+4)+1 by omega, pow_succ, ih]
    simp only [Nat.cast_succ, quotientTail]
    ring

/-- A fixed complement to the free centroid-quartic readout after division. -/
theorem contact_projection {K : Type*} [CommRing K] (x μ q u v w a b c : K) :
    (x^4*(x-1)^2*q + u*x^5 + v*x^4 + w*x^3 + a*x^2 + b*x + c) -
        (v*(x^4-4*μ*x^3) + a*x^2 + b*x+c) =
      x^4*(x-1)^2*q + u*x^5 + (w+4*μ*v)*x^3 := by ring

/-- The one exceptional centroid in the normalized transverse slice. -/
theorem transverse_centroid {μ c : ℝ} (hg : μ ≠ 1/4) (h : c*(1-4*μ)=0) : c=0 := by
  rcases mul_eq_zero.mp h with h'|h'
  · exact h'
  · exact False.elim (hg (by linarith))

/-- The derivative sign at the last zero of the minimum selects one side of the slice. -/
theorem last_contact_side {a b v : ℝ} (hd : b-a ≠ 0) (hv : 0 < v)
    (h : 0 ≤ -v*((3*a+b)/(b-a))) : (1:ℝ)/4 ≤ -a/(b-a) := by
  have hs : (3*a+b)/(b-a) ≤ 0 := by
    by_contra! hn
    exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hv) hn)
  have hid : (3*a+b)/(b-a) = 1-4*(-a/(b-a)) := by field_simp; ring
  rw [hid] at hs
  linarith

theorem concrete_regular_minor : (12:ℤ)*44-8*52=112 := by norm_num

#print axioms base_positive
#print axioms osculating_identity
#print axioms min_crossing
#print axioms power_remainder
#print axioms contact_projection
#print axioms transverse_centroid
#print axioms last_contact_side
#print axioms concrete_regular_minor
end
end MF25Contact
