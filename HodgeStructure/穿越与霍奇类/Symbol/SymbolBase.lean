import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
noncomputable section
open Polynomial
namespace PeriodSymbols
variable {K : Type*} [Field K] {A B : K} {m : ℕ}

structure Smooth (A B : K) : Prop where
  x : 1 + A ≠ 0
  y : 1 + B ≠ 0
  both : 1 + A + B ≠ 0

def left (A : K) := C (1+A)*X + C A
def right (B : K) := C B*X + C (1+B)
def U (A : K) (m : ℕ) := X^(m-1)*left A
def V (B : K) := right B

theorem left_natDegree (h : Smooth A B) : (left A).natDegree = 1 := by
  unfold left
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_C_mul_X _ h.x
  · rw [natDegree_C,natDegree_C_mul_X _ h.x]; decide

theorem nv (h : Smooth A B) : V B ≠ 0 := by
  intro he
  have ht := congrArg (eval 0) he
  simp [V,right] at ht
  exact h.y ht

theorem nu (h : Smooth A B) : U A m ≠ 0 := by
  have hl : left A ≠ 0 := by
    intro ha
    have := left_natDegree h
    simp [ha] at this
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hl

theorem degree (h : Smooth A B) (hm : 1 ≤ m) : (U A m).natDegree = m := by
  have hl : left A ≠ 0 := by
    intro ha
    have := left_natDegree h
    simp [ha] at this
  rw [U,natDegree_mul (pow_ne_zero _ X_ne_zero) hl,natDegree_X_pow,left_natDegree h]
  omega

theorem coprime (h : Smooth A B) : IsCoprime (U A m) (V B) := by
  have hx : IsCoprime X (V B) := by
    refine ⟨-C B * C ((1+B)⁻¹),C ((1+B)⁻¹),?_⟩
    have hc := congrArg (C : K →+* K[X]) (inv_mul_cancel₀ h.y)
    rw [map_mul,map_one] at hc
    unfold V right
    linear_combination hc
  have hl : IsCoprime (left A) (V B) := by
    refine ⟨-C B * C ((1+A+B)⁻¹),C (1+A) * C ((1+A+B)⁻¹),?_⟩
    have hc := congrArg (C : K →+* K[X]) (inv_mul_cancel₀ h.both)
    simp only [map_mul,map_add,map_one] at hc
    unfold left V right
    simp only [map_add,map_one]
    linear_combination hc
  exact hx.pow_left.mul_left hl

theorem syzygy (h : Smooth A B) (hm : 1 ≤ m) {p q : K[X]}
    (hq : q.natDegree < m) (hr : p * U A m + q * V B = 0) :
    p = 0 ∧ q = 0 := by
  have hd : U A m ∣ q * V B := ⟨-p,by linear_combination hr⟩
  have he : q = 0 := by
    by_contra hne
    have ht := natDegree_le_of_dvd ((coprime h).dvd_of_dvd_mul_right hd) hne
    rw [degree h hm] at ht
    omega
  rw [he,zero_mul,add_zero] at hr
  exact ⟨(mul_eq_zero.mp hr).resolve_right (nu h),he⟩

end PeriodSymbols
end