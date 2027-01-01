import WidthLevel
import Mathlib.Algebra.Ring.Basic

/-! A common high-order summand need not vanish. It survives a near-identity
change of basis. Square endomorphism rings include padded rectangular tests. -/

namespace WidthTransfer

variable {R : Type*} [Ring R] {w : R}

theorem high_vanish {n h : ℕ} (hw : w^n = 0) (hh : n ≤ h) : w^h = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [pow_add,hw,zero_mul]

theorem cross {n d e : ℕ} (hw : w^n = 0)
    (hc : ∀ x, Commute w x) (h : n ≤ d+e) (L H : R) :
    w^d*L*(w^e*H)=0 := by
  rw [← mul_assoc, mul_assoc (w^d), ← ((hc L).pow_left e).eq,
     ← mul_assoc, ← pow_add, high_vanish hw h, zero_mul, zero_mul]

theorem common {n d e : ℕ} (hw : w^n = 0) (hc : ∀ x, Commute w x)
    (h : n ≤ d+e) {A B L M F G H : R}
    (hl : A = 1+w^d*L) (hr : B = 1+w^d*M) (hf : A*F*B=G) :
    A*(F+w^e*H)*B=G+w^e*H := by
  rw [mul_add, add_mul, hf, hl, hr, add_mul, one_mul, cross hw hc h,
      add_zero, mul_add, mul_one, cross hw hc (show n ≤ e+d by omega), add_zero]

theorem retain {a m b q : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) (hb : 2 ≤ b)
    (hw : w^(b*(a*m)+q) = 0) (hc : ∀ x, Commute w x)
    {A B L M F G H : R}
    (hl : A = 1+w^(b-2+q)*L) (hr : B = 1+w^(b-2+q)*M)
    (hf : A*F*B=G) :
    let e := high b (2*a-2) (cut (a*m) (2*a-2))
    A*(F+w^e*H)*B=G+w^e*H := by
  obtain ⟨h₁,h₂⟩ := lengths ha hm
  have h := high_enough hb h₁ h₂ q
  rw [Nat.add_comm (high _ _ _)] at h
  exact common hw hc h hl hr hf

end WidthTransfer
