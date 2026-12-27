import SecondPoleLinkPeakExtraWeight
import SecondPoleLinkPeakExtraShape

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

def Decays (v : Valuation K Γ) (μ : K) (n : ℕ) (C : Γ) (t : K) : Prop :=
  v (μ^n*t)<C

def Fits (v : Valuation K Γ) (μ : K) (n : ℕ) (C : Γ) (t : K) : Prop :=
  v (μ^n*t)≤C

variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}
section
variable {n m : ℕ} {C : Γ} {t u : K}
theorem Decays.add (a : Decays v μ n C t) (b : Decays v μ n C u) :
    Decays v μ n C (t+u) := by
  unfold Decays
  rw [mul_add]
  exact v.map_add_lt a b

theorem Decays.sub (a : Decays v μ n C t) (b : Decays v μ n C u) :
    Decays v μ n C (t-u) := by
  unfold Decays
  rw [mul_sub]
  exact v.map_sub_lt a b

theorem Decays.right (a : Decays v μ n C t) (b : v u≤1) :
    Decays v μ n C (t*u) := by
  unfold Decays
  rw [←mul_assoc,map_mul]
  exact (mul_le_of_le_one_right zero_le b).trans_lt a

theorem Decays.extend (a : Decays v μ n C t) (b : Decays v μ m 1 u) :
    Decays v μ (n+m) C (t*u) := by
  unfold Decays
  rw [pow_add,mul_mul_mul_comm,map_mul]
  exact (mul_le_of_le_one_right zero_le (le_of_lt b)).trans_lt a

theorem Fits.extend (a : Fits v μ n C t) (pos : 0<C) (b : Decays v μ m 1 u) :
    Decays v μ (n+m) C (t*u) := by
  unfold Decays
  rw [pow_add,mul_mul_mul_comm,map_mul]
  exact (mul_le_mul_of_nonneg_right a zero_le).trans_lt (mul_lt_of_lt_one_right pos b)

end

structure Bounds (v : Valuation K Γ) (μ : K) (A B : Γ) (x : Raw K) : Prop where
  posA : 0<A
  posB : 0<B
  mu : v μ<1
  a : v x.a≤A
  b : v x.b≤B
  z : v x.z<1
  label : ∀ j, v (x.y j)≤1
  scalar : ∀ k : ℕ, k≠0 → v (k:K)=1
  pair : v x.z≤A*B
  weak : v μ≤B
  strict : v μ*v x.z<A
  narrow : v μ*A^2<1
  cubic : v μ*A^2≤B
  high : v μ*v x.d<1
  f : v (μ*x.f)≤A
  g : v (μ*x.g)≤B
  e : v (μ*x.e)≤A*B

namespace Bounds
variable (h : Bounds v μ A B x)
include h

theorem rational (n m : ℕ) (hn : n≠0) (hm : m≠0) : v ((n:K)/(m:K))≤1 := by
  rw [map_div₀,h.scalar _ hn,h.scalar _ hm,div_one]

theorem narrowA : v μ*A<1 := by
  rcases le_or_gt A 1 with k|k
  · exact (mul_le_of_le_one_right zero_le k).trans_lt h.mu
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ k.le (show (2:ℕ)≠0 by decide)) zero_le).trans_lt h.narrow

theorem small :
    Decays v μ 1 1 1 ∧ Decays v μ 1 1 x.a ∧ Decays v μ 1 1 (x.a^2) ∧
    Decays v μ 1 1 x.d ∧ Decays v μ 2 1 x.f ∧ Decays v μ 2 1 (x.a*x.f) ∧
    Decays v μ 3 1 (x.f^2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Decays
    rw [pow_one,mul_one]
    exact h.mu
  · unfold Decays
    rw [pow_one,map_mul]
    exact (mul_le_mul_of_nonneg_left h.a zero_le).trans_lt h.narrowA
  · unfold Decays
    rw [pow_one,map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.a _) zero_le).trans_lt h.narrow
  · unfold Decays
    rw [pow_one,map_mul]
    exact h.high
  · unfold Decays
    rw [sq,mul_assoc,map_mul]
    exact (mul_le_mul_of_nonneg_left h.f zero_le).trans_lt h.narrowA
  · unfold Decays
    rw [sq,mul_mul_mul_comm,map_mul,map_mul v μ x.a,mul_assoc]
    have b := mul_le_mul h.a h.f zero_le zero_le
    rw [←sq] at b
    exact (mul_le_mul_of_nonneg_left b zero_le).trans_lt h.narrow
  unfold Decays
  rw [show μ^3*x.f^2=μ*(μ*x.f)^2 by ring,map_mul,map_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.f _) zero_le).trans_lt h.narrow

theorem primary :
    Fits v μ 0 A x.a ∧ Fits v μ 1 A x.f ∧ Decays v μ 1 A x.z := by
  unfold Fits Decays
  rw [pow_zero,one_mul,pow_one,map_mul v μ x.z]
  exact ⟨h.a,h.f,h.strict⟩

theorem secondary :
    Fits v μ 0 B x.b ∧ Fits v μ 1 B x.g ∧ Fits v μ 1 B (x.a^2) ∧ Fits v μ 1 B 1 ∧
    Decays v μ 1 B (x.a*x.z) ∧ Decays v μ 1 B x.z ∧ Decays v μ 2 B (x.f*x.z) ∧
    Decays v μ 2 B (x.a*x.e) ∧ Decays v μ 2 B x.e := by
  have n₁ : v μ*(A*B)<B := by rw [←mul_assoc];exact mul_lt_of_lt_one_left h.posB h.narrowA
  have n₂ : v μ*(A*(A*B))<B := by
    rw [←mul_assoc A,←sq,←mul_assoc]
    exact mul_lt_of_lt_one_left h.posB h.narrow
  unfold Fits Decays
  rw [pow_zero,one_mul,pow_one,mul_one]
  refine ⟨h.b,h.g,?_,h.weak,?_,?_,?_,?_,?_⟩
  · rw [map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.a _) zero_le).trans h.cubic
  · rw [map_mul,map_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul h.a h.pair zero_le zero_le) zero_le).trans_lt n₂
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_right h.weak zero_le).trans_lt (mul_lt_of_lt_one_right h.posB h.z)
  · rw [sq,mul_assoc,←mul_assoc μ x.f,map_mul,map_mul v (μ*x.f)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul h.f h.pair zero_le zero_le) zero_le).trans_lt n₂
  · rw [sq,mul_mul_mul_comm,map_mul,map_mul v μ x.a,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul h.a h.e zero_le zero_le) zero_le).trans_lt n₂
  rw [sq,mul_assoc,map_mul]
  exact (mul_le_mul_of_nonneg_left h.e zero_le).trans_lt n₁

end Bounds

#print axioms Decays
#print axioms Fits
#print axioms Decays.add
#print axioms Decays.sub
#print axioms Decays.right
#print axioms Decays.extend
#print axioms Fits.extend
#print axioms Bounds
#print axioms Bounds.rational
#print axioms Bounds.narrowA
#print axioms Bounds.small
#print axioms Bounds.primary
#print axioms Bounds.secondary
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
