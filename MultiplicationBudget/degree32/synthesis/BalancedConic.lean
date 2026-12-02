import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MF25.BalancedConic

theorem angle_to_conic {K : Type*} [Field K] [CharZero K] (r z : K)
    (h : 960*z^2= -(143-440*r+20*r^2)) :
    (r-11)^2+3*(4*z)^2=2277/20 := by
  linear_combination (1/20:K)*h

/-- Every integral homogeneous solution is imprimitive at 5. -/
theorem conic_mod_five (x y w : ℤ)
    (h : 20*(x^2+3*y^2)=2277*w^2) :
    (5:ℤ)∣x ∧ (5:ℤ)∣y ∧ (5:ℤ)∣w := by
  have h₀ := congrArg (fun t : ℤ => (t : ZMod 5)) h
  push_cast at h₀
  have rule₁ : ∀ w : ZMod 5, (20:ZMod 5)=0 ∧ (2277*w^2=0 → w=0) := by decide
  have hw : (w : ZMod 5)=0 := (rule₁ w).2 (by rw [←h₀,(rule₁ w).1];ring)
  have hw' := (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp hw
  obtain ⟨t,ht⟩ := hw'
  have h₁ : 4*(x^2+3*y^2)=5*(2277*t^2) := by
    norm_num at ht
    rw [ht] at h
    nlinarith
  have h₂ := congrArg (fun a : ℤ => (a : ZMod 5)) h₁
  push_cast at h₂
  have rule₂ : ∀ a b : ZMod 5, 4*(a^2+3*b^2)=0 → a=0 ∧ b=0 := by decide
  have hp := rule₂ x y (by simpa only [show (5:ZMod 5)=0 by decide,zero_mul] using h₂)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hp.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp hp.2,⟨t,ht⟩⟩

#print axioms angle_to_conic
#print axioms conic_mod_five
end MF25.BalancedConic
