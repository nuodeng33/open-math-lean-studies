module
public import PencilTwist.NormPair
public import Mathlib.Tactic.NormNum

/-! Norm descent for the four-variable form in Section 3.4. -/
@[expose] public section
namespace MultiplicationBudget.PencilTwist
noncomputable section
set_option maxHeartbeats 1600000

def Binary {K : Type*} [Field K] (a : K) : Prop :=
  ∀ x y : K, x^2 - a*y^2 = 0 → x = 0 ∧ y = 0

def Anisotropic (K : Type*) [Field K] : Prop :=
  ∀ x y u v : K, 10*(x^2 - 3*y^2) = 3*(u^2 - 2*v^2) →
    x = 0 ∧ y = 0 ∧ u = 0 ∧ v = 0

variable {K E : Type*} [Field K] [Field E]

theorem binary_three (h : Anisotropic K) : Binary (3 : K) := by
  intro x y he
  have t := h x y 0 0 (by simp [he])
  exact ⟨t.1,t.2.1⟩

theorem binary_two (h : Anisotropic K) : Binary (2 : K) := by
  intro x y he
  exact (h 0 0 x y (by simp [he])).2.2

variable [Algebra K E] [FiniteDimensional K E]

theorem binary_odd {a : K} (ha : Binary a) (ho : Odd (Module.finrank K E)) :
    Binary (algebraMap K E a) := by
  intro x y he
  obtain ⟨m,hm⟩ := ho
  rw [mul_comm 2 m] at hm
  have h := congrArg (Algebra.norm K) (sub_eq_zero.mp he)
  rw [map_mul,map_pow,map_pow,Algebra.norm_algebraMap,hm,pow_succ a (m*2),pow_mul] at h
  have hx := (ha (Algebra.norm K x) (a^m * Algebra.norm K y) (by
    rw [h]
    ring)).1
  have hx' : x = 0 := Algebra.norm_eq_zero_iff.mp hx
  have hn : a ≠ 0 := fun hz => one_ne_zero (ha 0 1 (by simp [hz])).2
  rw [hx',zero_pow (by decide : 2 ≠ 0),zero_sub,neg_eq_zero] at he
  have z := (mul_eq_zero.mp he).resolve_left
    ((map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hn)
  exact ⟨hx',eq_zero_of_pow_eq_zero z⟩

/-- The norm of a represented binary value is again represented.
In odd degree the two scalar norm factors become 10 and 3 times squares. -/
theorem anisotropic_odd [CharZero K] (h : Anisotropic K)
    (ho : Odd (Module.finrank K E)) : Anisotropic E := by
  intro x y u v he
  obtain ⟨r,s,h₁⟩ := norm_pair E (3 : K) x y
  obtain ⟨t,z,h₂⟩ := norm_pair E (2 : K) u v
  rw [Algebra.smul_def,map_ofNat] at h₁ h₂
  have e := congrArg (Algebra.norm K) he
  have m10 : Algebra.norm K (10 : E) = 10 ^ Module.finrank K E := by
    simpa only [map_ofNat] using Algebra.norm_algebraMap (S:=E) (10 : K)
  have m3 : Algebra.norm K (3 : E) = 3 ^ Module.finrank K E := by
    simpa only [map_ofNat] using Algebra.norm_algebraMap (S:=E) (3 : K)
  have hodd := ho
  obtain ⟨m,hm⟩ := ho
  rw [mul_comm 2 m] at hm
  rw [map_mul,map_mul,h₁,h₂,m10,m3,hm,pow_succ (10:K) (m*2),pow_mul,pow_succ (3:K) (m*2),pow_mul] at e
  have hzero := h (10^m*r) (10^m*s) (3^m*t) (3^m*z) (by
    calc
      _ = (10^m)^2*10*(r^2 - 3*s^2) := by ring
      _ = (3^m)^2*3*(t^2 - 2*z^2) := e
      _ = _ := by ring)
  obtain ⟨hr,hs,ht,hz⟩ := hzero
  have hn : (10 : K)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hn' : (3 : K)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [(mul_eq_zero.mp hr).resolve_left hn,(mul_eq_zero.mp hs).resolve_left hn] at h₁
  rw [(mul_eq_zero.mp ht).resolve_left hn',(mul_eq_zero.mp hz).resolve_left hn'] at h₂
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,Algebra.norm_eq_zero_iff] at h₁ h₂
  have e₁ := binary_odd (binary_three h) (E:=E) hodd
  have e₂ := binary_odd (binary_two h) (E:=E) hodd
  rw [map_ofNat] at e₁ e₂
  exact ⟨(e₁ x y h₁).1,(e₁ x y h₁).2,e₂ u v h₂⟩

#print axioms binary_odd
#print axioms anisotropic_odd
end
end MultiplicationBudget.PencilTwist
