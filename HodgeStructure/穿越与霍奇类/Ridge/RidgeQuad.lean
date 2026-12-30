import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring

namespace Ridge
variable {V : Type*}

structure Quad (V : Type*) where
  q : V → ℤ
  b : V → V → ℤ
  l : V → ℤ
  add : V → V → ℤ → ℤ → V
  form (x w : V) (s t : ℤ) :
    q (add x w s t) = s^2*q x + s*t*b x w + t^2*q w
  polar (x y w : V) (s t : ℤ) :
    b (add x y s t) w = s*b x w + t*b y w
  linear (x w : V) (s t : ℤ) :
    l (add x w s t) = s*l x + t*l w
  symm (x y : V) : b x y = b y x
  diag (x : V) : b x x = 2*q x

def step (Q : Quad V) (x w : V) : V :=
  Q.add x w (Q.b x w) (-Q.q x)

theorem doubled (Q : Quad V) (x w : V) :
    Q.q (step Q x w) = Q.q x ^ 2 * Q.q w := by
  rw [step, Q.form]
  ring

theorem keep_unit {p u v t : ℤ} (hn : ¬ p ∣ u) (hv : p ∣ v) :
    ¬ p ∣ u + -v*t := by
  intro h
  have f := dvd_sub h (dvd_mul_of_dvd_left (dvd_neg.mpr hv) t)
  rw [add_sub_cancel_right] at f
  exact hn f

def seed (Q : Quad V) (p : ℤ) : Prop :=
  ∃ x w : V, p ∣ Q.q x ∧ ¬ p ∣ Q.b x w ∧ ¬ p ∣ Q.l x

theorem develop (Q : Quad V) {p : ℤ} (hp : Prime p) (h : seed Q p) (k : ℕ) :
    ∃ x w : V, p ∣ Q.q x ∧ ¬ p ∣ Q.b x w ∧ ¬ p ∣ Q.l x ∧ p^k ∣ Q.q x := by
  induction k with
  | zero =>
    obtain ⟨x,w,hx,hw,hl⟩ := h
    exact ⟨x,w,hx,hw,hl,by simp⟩
  | succ k ih =>
    obtain ⟨x,w,hx,hw,hl,hk⟩ := ih
    have hd : p^(k+1) ∣ Q.q (step Q x w) := by
      rw [pow_succ, doubled, sq]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hk hx) _
    refine ⟨step Q x w,w,dvd_trans (dvd_pow_self _ k.succ_ne_zero) hd,?_,?_,hd⟩
    · rw [step,Q.polar]
      exact keep_unit (fun e => (hp.dvd_or_dvd e).elim hw hw) hx
    · rw [step,Q.linear]
      exact keep_unit (fun e => (hp.dvd_or_dvd e).elim hw hl) hx

end Ridge
