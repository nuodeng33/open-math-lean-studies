import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace ReachCritical
variable {K : Type*} [Field K] [CharZero K]

def odd (a p r q t u : K) : Prop :=
  let A := -(a-1)*t-2*p-u
  let B := (a-3)*r
  ∀ x : K, A*x+B*x^3=0 ∧ A*x^3+B*x^5+2*x*(q+(t-p)*x^2-r*x^4)=0

theorem cancel {a p r q t u : K} (h : odd a p r q t u) :
    q=0 ∧ r=0 ∧ t=p ∧ (a+1)*p = -u := by
  unfold odd at h
  dsimp at h
  have e (x : K) : 2*x*(q+(t-p)*x^2-r*x^4)=0 := by
    linear_combination (h x).2 - x^2*(h x).1
  have s : r=0 := by
    linear_combination -(1/48:K)*(e 1) + (1/60:K)*(e 2) - (1/240:K)*(e 3)
  have l : t=p := by
    linear_combination (1/12:K)*(e 2) - (1/6:K)*(e 1) + 5*s
  have k : q=0 := by
    linear_combination (1/2:K)*(e 1) - l + s
  refine ⟨k,s,l,?_⟩
  linear_combination -(h 1).1 + (a-3)*s - (a-1)*l

theorem gauge {a α β p r q t p' r' q' t' u v : K}
    (f : odd a p r q t u) (g : odd a p' r' q' t' v)
    (h1 : α*p+p'+β*q = -1) (h2 : α*r+r'+β*t = 0)
    (h3 : α*p'+q+β*q' = 0) (h4 : α*r'+t+β*t' = 0) :
    α=0 ∧ β=0 ∧ p=0 ∧ p'= -1 := by
  obtain ⟨z1,z2,z3,_⟩ := cancel f
  obtain ⟨w1,w2,w3,_⟩ := cancel g
  rw [z1,mul_zero,add_zero] at h1
  rw [z2,w2,z3,mul_zero,zero_add,zero_add] at h2
  rw [z1,w1,mul_zero,add_zero,add_zero] at h3
  rw [w2,z3,w3,mul_zero,zero_add] at h4
  have hp : p=0 := by
    by_contra np
    have b0 := (mul_eq_zero.mp h2).resolve_right np
    rw [b0,zero_mul,add_zero] at h4
    exact np h4
  rw [hp,mul_zero,zero_add] at h1
  rw [h1,mul_neg_one,neg_eq_zero] at h3
  rw [hp,h1,zero_add,mul_neg_one,neg_eq_zero] at h4
  exact ⟨h3,h4,hp,h1⟩

end ReachCritical
