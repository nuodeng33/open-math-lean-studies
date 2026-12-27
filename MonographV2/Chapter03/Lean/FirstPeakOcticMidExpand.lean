import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The least two primary direction scales and the condition for exactly one of the swapped and direct pairs of auxiliary columns to contribute. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

structure Reserve (Γ : Type) [LinearOrderedCommGroupWithZero Γ] where
  r : Γ
  w : Γ
  m : Γ
  u : Γ
  v : Γ
  d : Γ
  r0 : 0<r
  w0 : 0<w
  m0 : 0<m
  r1 : r<1
  w1 : w<1
  m1 : m<1
  u1 : u<1
  v1 : v<1
  d1 : d<1
  sep : v≠r^3
  lower : r^5*w≤d

namespace Reserve
variable (k : Reserve Γ)

def W := k.r^3*k.w
def a := max k.u (max (k.m*k.v^2) (k.m*k.r^6))
def b := max k.v (k.m*k.W*k.a^2)

theorem W0 : 0<k.W := mul_pos (pow_pos k.r0 _) k.w0
theorem W1 : k.W<1 := (mul_le_of_le_one_right zero_le k.w1.le).trans_lt
  (pow_lt_one₀ zero_le k.r1 (by decide))
theorem d0 : 0<k.d := (mul_pos (pow_pos k.r0 _) k.w0).trans_le k.lower
theorem u_le : k.u≤k.a := le_max_left _ _
theorem v_le : k.v≤k.b := le_max_left _ _
theorem base : k.m*k.r^6≤k.a := (le_max_right _ _).trans (le_max_right _ _)
theorem below : k.m*k.v^2≤k.a := (le_max_left _ _).trans (le_max_right _ _)
theorem swap : k.m*k.W*k.a^2≤k.b := le_max_right _ _
theorem a0 : 0<k.a := (mul_pos k.m0 (pow_pos k.r0 _)).trans_le k.base
theorem b0 : 0<k.b := (mul_pos (mul_pos k.m0 k.W0) (pow_pos k.a0 _)).trans_le k.swap

theorem a1 : k.a<1 := max_lt k.u1
  (max_lt ((mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le k.v1.le)).trans_lt k.m1)
    ((mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le k.r1.le)).trans_lt k.m1))

theorem b1 : k.b<1 := max_lt k.v1
  ((mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le k.a1.le)).trans_lt
    ((mul_le_of_le_one_right zero_le k.W1.le).trans_lt k.m1))

theorem lag {u : Γ} (p : 0<u) (q : u<1) : k.m*u^2<u := by
  rw [sq]
  exact (mul_le_of_le_one_left zero_le k.m1.le).trans_lt (mul_lt_of_lt_one_right p q)

theorem low : k.m*k.W*k.a^2<k.a := by
  rw [mul_right_comm]
  exact (mul_le_of_le_one_right zero_le k.W1.le).trans_lt (k.lag k.a0 k.a1)

theorem pair : k.m*k.b^2≤k.a := by
  rcases le_total (k.m*k.W*k.a^2) k.v with j|j
  · rw [b,max_eq_left j];exact k.below
  have t : k.b<k.a := (show k.b=k.m*k.W*k.a^2 from max_eq_right j).trans_lt k.low
  exact ((k.lag k.b0 k.b1).trans t).le

theorem attained (u : k.u<k.a) (p : k.m*k.b^2<k.a) (q : k.m*k.r^6<k.a) : False := by
  have t : k.m*k.v^2<k.a :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le k.v_le _) zero_le).trans_lt p
  exact lt_irrefl k.a (max_lt u (max_lt t q))

theorem swapped (s : k.d≤k.a*k.b) (t : k.m*k.W*k.a^2=k.b) :
    k.u=k.a ∧ k.m*k.b^2<k.a ∧ k.m*k.r^6<k.a := by
  have j : k.m*k.b^2<k.a := (k.lag k.b0 k.b1).trans (t.symm.trans_lt k.low)
  have v : k.W*k.r^2=k.r^5*k.w := by
    rw [W,mul_right_comm,←pow_add]
  have w : k.r^2≤k.m*k.a^2*k.a := by
    apply (mul_le_mul_iff_right₀ k.W0).mp
    rw [v]
    have e : k.W*(k.m*k.a^2*k.a)=k.a*k.b := by rw [←t];ac_rfl
    rw [e];exact k.lower.trans s
  have q : k.m*k.r^6<k.a := by
    have h : k.r^2<k.a := w.trans_lt
      ((mul_le_of_le_one_right zero_le k.a1.le).trans_lt (k.lag k.a0 k.a1))
    exact (mul_le_of_le_one_left zero_le k.m1.le).trans_lt
      ((pow_le_pow_of_le_one zero_le k.r1.le (by decide : 2≤6)).trans_lt h)
  exact ⟨k.u_le.eq_of_not_lt (fun z => k.attained z j q),j,q⟩

theorem direct (t : k.m*k.W*k.a^2<k.b) :
    k.v=k.b ∧ (k.m*k.b^2<k.a ∨ k.m*k.r^6<k.a) := by
  have e : k.v=k.b := k.v_le.eq_of_not_lt (fun q => lt_irrefl _ (max_lt q t))
  by_cases h : k.m*k.b^2<k.a
  · exact ⟨e,.inl h⟩
  refine ⟨e,.inr (lt_of_le_of_ne k.base (fun u => ?_))⟩
  apply k.sep
  rw [e]
  apply (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul]
  exact mul_left_cancel₀ k.m0.ne' ((k.pair.eq_of_not_lt h).trans u.symm)

#print axioms pair
#print axioms attained
#print axioms swapped
#print axioms direct
end Reserve
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! If the mixed size exceeds the product, enlarge only a deficient direction. A common square root is used to compare sizes, and the resulting two direction bounds remain strict. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

namespace Reserve
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (k : Reserve Γ)

structure Pair (a b : Γ) : Prop where
  au : k.u≤a
  bv : k.v≤b
  a0 : 0<a
  b0 : 0<b
  a1 : a<1
  b1 : b<1
  mixed : k.d≤a*b
  base : k.m*k.r^6≤a
  pair : k.m*b^2≤a
  swap : k.m*k.W*a^2≤b

theorem standard (h : k.d≤k.a*k.b) : k.Pair k.a k.b :=
  ⟨k.u_le,k.v_le,k.a0,k.b0,k.a1,k.b1,h,k.base,k.pair,k.swap⟩

theorem second_smaller {t : Γ} (t0 : 0<t) (t1 : t<1) : k.m*k.W*t^2<t := by
  rw [mul_right_comm]
  exact (mul_le_of_le_one_right zero_le k.W1.le).trans_lt (k.lag t0 t1)

theorem expand (h : k.a*k.b<k.d) {s : Γ} (hs : s^2=k.d) :
    ∃ a b, k.Pair a b ∧ a*b=k.d ∧ k.m*b^2<a ∧ k.m*k.W*a^2<b ∧
      ((k.u<a ∧ k.m*k.r^6<a) ∨ k.v<b) := by
  have sp : 0<s := pos_of_ne_zero (fun w => by
    rw [w,zero_pow (by decide)] at hs
    exact k.d0.ne' hs.symm)
  have su : s<1 := lt_of_not_ge (fun z =>
    (one_le_pow₀ (n:=2) z).not_gt (hs.trans_lt k.d1))
  rcases le_or_gt s k.a with y|y
  · let b := k.d/k.a
    have e : k.a*b=k.d := mul_div_cancel₀ _ k.a0.ne'
    have u : k.b<b := (mul_lt_mul_iff_right₀ k.a0).mp (h.trans_eq e.symm)
    have z : b≤s := by
      rw [show b=k.d/k.a from rfl,div_le_iff₀ k.a0,←hs,sq]
      exact mul_le_mul_of_nonneg_left y zero_le
    have l := k.b0.trans u
    have j := z.trans_lt su
    have t := (k.lag l j).trans_le (z.trans y)
    have x := k.swap.trans_lt u
    exact ⟨k.a,b,⟨k.u_le,k.v_le.trans u.le,k.a0,l,k.a1,j,e.ge,k.base,t.le,x.le⟩,
      e,t,x,.inr (k.v_le.trans_lt u)⟩
  rcases le_or_gt s k.b with r|r
  · let a := k.d/k.b
    have e : a*k.b=k.d := div_mul_cancel₀ _ k.b0.ne'
    have u : k.a<a := (mul_lt_mul_iff_left₀ k.b0).mp (h.trans_eq e.symm)
    have z : a≤s := by
      rw [show a=k.d/k.b from rfl,div_le_iff₀ k.b0,←hs,sq]
      exact mul_le_mul_of_nonneg_left r zero_le
    have l := k.a0.trans u
    have j := z.trans_lt su
    have t := k.pair.trans_lt u
    have x := (k.second_smaller l j).trans_le (z.trans r)
    exact ⟨a,k.b,⟨k.u_le.trans u.le,k.v_le,l,k.b0,j,k.b1,e.ge,k.base.trans u.le,t.le,x.le⟩,
      e,t,x,.inl ⟨k.u_le.trans_lt u,k.base.trans_lt u⟩⟩
  rw [sq] at hs
  exact ⟨s,s,⟨k.u_le.trans y.le,k.v_le.trans r.le,sp,sp,su,su,hs.ge,k.base.trans y.le,
    (k.lag sp su).le,(k.second_smaller sp su).le⟩,hs,k.lag sp su,k.second_smaller sp su,
    .inr (k.v_le.trans_lt r)⟩

theorem root_size {K : Type} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (x : A.ValueGroup) : ∃ s, s^2=x := by
  obtain ⟨a,z⟩ := A.valuation_surjective x
  obtain ⟨b,e⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0<2)
  exact ⟨A.valuation b,by rw [←map_pow,e,z]⟩

#print axioms standard
#print axioms expand
#print axioms root_size
end Reserve
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
