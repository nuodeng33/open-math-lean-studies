module

public import LogRank.SlopeBase

/-! A new precision level after each group of forty-three blocks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Precision

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

/-- Start at time t, run j stages and decrease the price exponent from m to l. -/
inductive Run (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (t l : ℕ) : Run p t 0 l l
  | step {a t j m l : ℕ} (h₁ : 1 ≤ a) (h₂ : a ≤ 470)
      (hr : 7710*a*p ≤ 120*(4500*p+6*t)) (hm : 10 ≤ m) (hf : 16*a ≤ m+(7*a-3)+3)
      (rest : Run p (t+1) j m l) : Run p t (j+1) (m+(7*a-3)) l

namespace Run
variable {l i : ℕ}

theorem block (h₁ : 1 ≤ a) (h₂ : a ≤ 470) (hr : 7710*a*p ≤ 120*(4500*p+6*t))
    (hm : 10 ≤ m) (hf : 16*a ≤ m+(7*a-3)+3)
    (rest : Run p (t+n) j m l) :
    Run p t (n+j) (m+n*(7*a-3)) l := by
  induction n generalizing t with
  | zero => simpa using rest
  | succ n ih =>
    rw [Nat.succ_add,Nat.succ_mul,← Nat.add_assoc]
    rw [show t+(n+1) = t+1+n by omega] at rest
    apply step h₁ h₂ hr (by omega) (by omega)
    exact ih (by omega) rest

theorem ramp (hi : i ≤ 100) (hm : 10000 ≤ m)
    (rest : Run p (43*p*i) j m l) :
    Run p 0 (43*p*i+j) (m+(20339*i+602*i^2)*p) l := by
  induction i generalizing j m with
  | zero => simpa using rest
  | succ i ih =>
    have ha : 7710*(70+4*i)*p ≤ 120*(4500*p+6*(43*p*i)) := by
      ring_nf
      omega
    rw [Nat.mul_succ] at rest
    have hh := block (by omega) (by omega) ha (by omega) (by omega) rest
    have hr := ih (by omega) (by omega) hh
    rw [Nat.mul_succ (43*p),Nat.add_assoc (43*p*i)]
    rw [show 7*(70+4*i)-3 = 487+28*i by omega] at hr
    convert hr using 1
    ring

/-- One hundred increasing blocks, a plateau, then a short reduction to exponent ten. -/
theorem schedule (p : ℕ) :
    Run p 0 (5808*p+3760) (15050+13010696*p) 10 := by
  have tail : Run p (5808*p) 3760 15050 10 := by
    exact block (a := 1) (n := 3760) (by decide) (by decide)
      (by omega) (by decide) (by decide) (stop _ 10)
  have hh := block (a := 470) (t := 43*p*100) (n := 1508*p)
    (by decide) (by decide) (by omega) (by decide : 10 ≤ 15050) (by decide)
    (show Run p (43*p*100+1508*p) 3760 15050 10 by
      rw [show 43*p*100+1508*p = 5808*p by omega]; exact tail)
  have hr := ramp (by decide : 100 ≤ 100) (by omega) hh
  rw [show 43*p*100+(1508*p+3760) = 5808*p+3760 by omega,
    show 15050+1508*p*(7*470-3)+(20339*100+602*100^2)*p = 15050+13010696*p by omega] at hr
  exact hr

end Run

end LogRank.Precision
