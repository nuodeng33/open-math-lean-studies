import Mathlib.Tactic

namespace MF25.AJointAmplitude

variable {K : Type*} [Field K] {n : ℕ}

theorem certificate (D y : K) (hd : D ≠ 0) (c f : Fin n → K)
    (he : D * y^4 = ∑ i, c i * f i) (hf : ∀ i, f i = 0) : y = 0 := by
  simp only [hf, mul_zero, Finset.sum_const_zero] at he
  by_contra hn
  exact mul_ne_zero hd (pow_ne_zero 4 hn) he

variable [CharZero K]

/-- In particular A may be a polynomial ring and φ an evaluation map. -/
theorem evaluated_certificate {A : Type*} [CommRing A] (φ : A →+* K)
    (y : A) (D : ℤ) (hd : D ≠ 0) (c f : Fin n → A)
    (he : (D : A) * y^4 = ∑ i, c i * f i) (hf : ∀ i, φ (f i) = 0) : φ y = 0 := by
  have h := congrArg φ he
  simp only [map_mul, map_pow, map_intCast, map_sum] at h
  exact certificate (D : K) (φ y) (by exact_mod_cast hd)
    (fun i => φ (c i)) (fun i => φ (f i)) h hf

theorem joint_amplitude (R a b p q G u w T r : K)
    (hR : R = 12*a*b) (hab : a*b ≠ 0) (hp : p = -4*a) (hq : q = -4*b)
    (hu : 2*(1-G)*u = p) (hw : 2*(1-G)*w = q)
    (ht : T = 2*u*w + r) (he : T = R)
    (h₁ : G*(r + 8*G*u*w) = 0) (h₂ : G*((2-G)*r + 20*G*u*w) = 0) :
    G = 0 ∧ u = -2*a ∧ w = -2*b ∧ r = 4*a*b := by
  rw [hp] at hu
  rw [hq] at hw
  rw [he, hR] at ht
  have hg : G = 0 := by
    by_contra hn
    have h₃ := (mul_eq_zero.mp h₁).resolve_left hn
    have h₄ := (mul_eq_zero.mp h₂).resolve_left hn
    have hr : r ≠ 0 := by
      intro hz
      have hprod : u*w = 0 := by
        apply mul_left_cancel₀ hn
        linear_combination (h₃ - hz) / 8
      apply hab
      linear_combination (ht + 2*hprod + hz) / 12
    have hG : G = -1/2 := by
      apply mul_right_cancel₀ hr
      linear_combination 5 * h₃ / 2 - h₄
    rw [hG] at h₃ hu hw
    have hu' : u = -4*a/3 := by linear_combination hu / 3
    have hw' : w = -4*b/3 := by linear_combination hw / 3
    rw [hu', hw'] at h₃ ht
    apply hab
    linear_combination 3 * (ht + h₃) / 4
  rw [hg] at hu hw
  have hu' : u = -2*a := by linear_combination hu / 2
  have hw' : w = -2*b := by linear_combination hw / 2
  rw [hu', hw'] at ht
  exact ⟨hg, hu', hw', by linear_combination -ht⟩

theorem odd_exclusion (vK x : ℤ) (hv : Odd vK) : vK ≠ 0 ∧ vK ≠ 10*x := by
  obtain ⟨m, hm⟩ := hv
  omega

theorem tenth_order_contradiction (vK x t : ℤ) (hv : Odd vK)
    (he : 8*x + vK = 17*x + t) (ht : t = x) : False := by
  apply (odd_exclusion vK x hv).2
  omega

#print axioms certificate
#print axioms evaluated_certificate
#print axioms joint_amplitude
#print axioms odd_exclusion
#print axioms tenth_order_contradiction

end MF25.AJointAmplitude
