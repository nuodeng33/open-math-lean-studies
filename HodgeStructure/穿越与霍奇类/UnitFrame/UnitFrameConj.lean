import Mathlib.Tactic.NoncommRing

namespace UnitChart
section
variable {R : Type*} [Ring R]

/-- Matrix denominator of the fractional linear action. -/
def denom (K D : R) := 1 - K * D

theorem numerator {D : R} (hd : D * D = -1) (K : R) :
    denom K D * D = D + K := by
  rw [denom, sub_mul, mul_assoc, hd]
  simp

theorem conjugate {D B : R} (hd : D * D = -1) (K : R)
    (h : B * denom K D = 1) (h' : denom K D * B = 1) :
    ((D + K) * B) * ((D + K) * B) = -1 := by
  have t := numerator hd K
  rw [← t]
  calc
    _ = denom K D * (D * (B * denom K D) * D) * B := by simp only [mul_assoc]
    _ = -1 := by rw [h, mul_one, hd]; simp [h']

theorem commDenom {K D P : R} (hk : K * P = P * K) (hd : D * P = P * D) :
    denom K D * P = P * denom K D := by
  simp only [denom, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hd]
  rw [← mul_assoc,hk,mul_assoc]

theorem invComm {A B P : R} (h : B * A = 1) (h' : A * B = 1)
    (c : A * P = P * A) : B * P = P * B := by
  calc
    _ = B * P * (A * B) := by rw [h',mul_one]
    _ = B * (P * A) * B := by simp only [mul_assoc]
    _ = (B * A) * P * B := by rw [← c]; simp only [mul_assoc]
    _ = P * B := by rw [h,one_mul]

theorem preserves {K D B P : R} (h : B * denom K D = 1)
    (h' : denom K D * B = 1) (hk : K * P = P * K) (hd : D * P = P * D) :
    (D+K)*B*P = P*((D+K)*B) := by
  have hb := invComm h h' (commDenom hk hd)
  rw [mul_assoc,hb,← mul_assoc,add_mul,hd,hk,← mul_add,mul_assoc]

theorem adjointIdentity {D K : R} (hk : D*(K*K) = K*(K*D)) :
    denom D K * (D+K) = (D+K) * denom K D := by
  rw [denom,denom]
  simp only [sub_mul,one_mul,mul_sub,mul_one,mul_add,add_mul,mul_assoc,hk]
  abel

theorem skew {D K B C : R} (hk : D*(K*K) = K*(K*D))
    (hb : denom K D * B = 1) (hc : C * denom D K = 1) :
    C * (-(D+K)) = -((D+K)*B) := by
  have t := congrArg (fun a => C * a * B) (adjointIdentity hk)
  rw [← mul_assoc C, hc, one_mul, ← mul_assoc C (D+K), mul_assoc (C*(D+K)), hb, mul_one] at t
  rw [mul_neg,t]

end
end UnitChart
