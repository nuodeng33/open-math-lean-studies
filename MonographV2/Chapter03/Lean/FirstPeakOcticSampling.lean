import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! Sampling a polynomial at positive integers controls every integral
value over a nonarchimedean field of residual characteristic zero.
The degree is unrestricted and the bound may be a nonunit. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic
open Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {b : Γ}

theorem sample_step (unit : ∀ n : ℕ, n≠0 → v (n:K)=1) (z : K) (hz : v z≤1)
    (d : ℕ) (p : K[X]) (hp : p.natDegree≤d) (k : ℕ)
    (h : ∀ j : ℕ, v (p.eval ((k+j+1:ℕ):K))<b) :
    v (p.eval z)<b := by
  induction d generalizing p k with
  | zero =>
    have e := h 0
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp),eval_C] at e ⊢
    exact e
  | succ d ih =>
    let x : K := ((k+1:ℕ):K)
    let q := p /ₘ (X-C x)
    have hq : q.natDegree≤d := by
      unfold q
      rw [natDegree_divByMonic _ (monic_X_sub_C x),natDegree_X_sub_C]
      omega
    have f (t : K) : p.eval x+(t-x)*q.eval t=p.eval t := by
      have a := modByMonic_add_div p (X-C x)
      rw [modByMonic_X_sub_C_eq_C_eval] at a
      have u := congrArg (fun g : K[X] => g.eval t) a
      simpa only [eval_add,eval_mul,eval_sub,eval_X,eval_C] using u
    have hx : v (p.eval x)<b := h 0
    have u : v (q.eval z)<b := by
      apply ih q hq (k+1)
      intro j
      let t : K := ((k+1+j+1:ℕ):K)
      have a : t-x=((j+1:ℕ):K) := by
        unfold t x
        push_cast
        ring
      have w : v (p.eval t)<b := by
        unfold t
        rw [show k+1+j+1=k+(j+1)+1 by omega]
        exact h (j+1)
      have r := v.map_sub_lt w hx
      rw [←f t,add_sub_cancel_left,a,map_mul,unit _ (by omega),one_mul] at r
      exact r
    rw [←f z]
    apply v.map_add_lt hx
    have t : v (z-x)≤1 := v.map_sub_le hz (unit (k+1) (by omega)).le
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le t).trans_lt u

theorem sampling (unit : ∀ n : ℕ, n≠0 → v (n:K)=1) (z : K) (hz : v z≤1)
    (p : K[X]) (h : ∀ j : ℕ, j≠0 → v (p.eval (j:K))<b) : v (p.eval z)<b :=
  sample_step v unit z hz p.natDegree p le_rfl 0 (fun j => h _ (by omega))

#print axioms sample_step
#print axioms sampling
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic
