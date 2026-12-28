module

public import LogRank.NilRoot

/-! A quadratic combination shortens the vanishing power by one. The mixed coefficient remains one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}


variable {R : Type} [CommRing R]

def joinPair (φ : ℝ →+* R) (t : ℝ) (a b : R) : R :=
  φ ((1-t)⁻¹) * ((φ (-t) * b + a) * (a+b))

theorem join_mixed (φ : ℝ →+* R) {t : ℝ} (ht : t < 1) {a b : R}
    (ha : a^2 = 0) (hb : b^2 = 0) : joinPair φ t a b = a*b := by
  have h₀ := sub_ne_zero.mpr ht.ne'
  have he : (φ (-t) * b+a)*(a+b) = φ (1-t) * (a*b) := by
    rw [map_sub,map_one,map_neg]
    linear_combination ha - φ t * hb
  rw [joinPair,he,← mul_assoc,← map_mul,inv_mul_cancel₀ h₀,map_one,one_mul]

theorem join_vanishes (φ : ℝ →+* R) {t : ℝ}
    (ht : (∑ i ∈ range (s+1), (-t)^i * (s.choose i:ℝ)^2) = 0)
    {a b : R} (ha : a^(s+1) = 0) (hb : b^(s+1) = 0) : joinPair φ t a b ^ s = 0 := by
  have he (i j : ℕ) (hi : i ≤ s) (hj : j ≤ s) :
      (φ (-t)*b)^i * a^(s-i) * (s.choose i : R) *
        (a^j * b^(s-j) * (s.choose j : R)) =
      if j=i then φ ((-t)^i * (s.choose i:ℝ)^2) * (a^s*b^s) else 0 := by
    rw [mul_pow]
    have hh : φ (-t)^i * b^i * a^(s-i) * (s.choose i : R) *
        (a^j * b^(s-j) * (s.choose j : R)) =
        (φ (-t)^i * (s.choose i:R) * (s.choose j:R)) * (a^(s-i+j)*b^(s-j+i)) := by
      rw [pow_add,pow_add]
      ring
    rw [hh]
    rcases lt_trichotomy j i with h|h|h
    · rw [ite_eq_right h.ne,pow_eq_zero_of_le (by omega : s+1 ≤ s-j+i) hb,mul_zero,mul_zero]
    · subst j
      rw [ite_eq_left rfl,Nat.sub_add_cancel hi,map_mul,map_pow,map_pow,map_natCast]
      ring
    rw [ite_eq_right h.ne',pow_eq_zero_of_le (by omega : s+1 ≤ s-i+j) ha,zero_mul,mul_zero]
  rw [joinPair,mul_pow,mul_pow,add_pow,add_pow,Finset.sum_mul]
  apply mul_eq_zero_of_right
  calc
    _ = ∑ i ∈ range (s+1), φ ((-t)^i * (s.choose i:ℝ)^2) * (a^s*b^s) := by
      apply sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      simp only [sum_congr rfl (s₁ := range (s+1))
        (fun j hj => he i j (Nat.le_of_lt_succ (mem_range.mp hi))
          (Nat.le_of_lt_succ (mem_range.mp hj)))]
      simp [hi]
    _ = 0 := by rw [← Finset.sum_mul,← map_sum,ht,map_zero,zero_mul]

end LogRank.NilTest
