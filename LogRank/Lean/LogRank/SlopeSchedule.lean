module

public import LogRank.SlopeBase

/-! The precision rises only as fast as the accumulated radius can pay for it. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slope

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

/-- Start at time t, run j stages and decrease the price exponent from m to l. -/
inductive Plan (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (t l : ℕ) : Plan p t 0 l l
  | step {a t j m l : ℕ} (h₁ : 1 ≤ a) (h₂ : a ≤ 470)
      (hr : 96*a*p ≤ 6720*p+6*t) (hm : 10 ≤ m) (hf : 16*a ≤ m+(7*a-3)+3)
      (rest : Plan p (t+1) j m l) : Plan p t (j+1) (m+(7*a-3)) l

namespace Plan
variable {l i : ℕ}

theorem block (h₁ : 1 ≤ a) (h₂ : a ≤ 470) (hr : 96*a*p ≤ 6720*p+6*t)
    (hm : 10 ≤ m) (hf : 16*a ≤ m+(7*a-3)+3)
    (rest : Plan p (t+n) j m l) :
    Plan p t (n+j) (m+n*(7*a-3)) l := by
  induction n generalizing t with
  | zero => simpa using rest
  | succ n ih =>
    rw [Nat.succ_add,Nat.succ_mul,← Nat.add_assoc]
    rw [show t+(n+1) = t+1+n by omega] at rest
    apply step h₁ h₂ hr (by omega) (by omega)
    exact ih (by omega) rest

theorem ramp (hi : i ≤ 400) (hm : 10000 ≤ m)
    (rest : Plan p (16*p*i) j m l) :
    Plan p 0 (16*p*i+j) (m+(7736*i+56*i^2)*p) l := by
  induction i generalizing j m with
  | zero => simpa using rest
  | succ i ih =>
    have ha : 96*(70+i)*p ≤ 6720*p+6*(16*p*i) := by apply le_of_eq;ring
    rw [Nat.mul_succ] at rest
    have hh := block (by omega) (by omega) ha (by omega) (by omega) rest
    have hr := ih (by omega) (by omega) hh
    rw [Nat.mul_succ (16*p),Nat.add_assoc (16*p*i)]
    rw [show 7*(70+i)-3 = 487+7*i by omega] at hr
    convert hr using 1
    ring

/-- Four hundred increasing blocks, a plateau, then a short reduction to exponent ten. -/
theorem schedule (p : ℕ) :
    Plan p 0 (8000*p+3760) (15050+17313600*p) 10 := by
  have tail : Plan p (8000*p) 3760 15050 10 := by
    exact block (a := 1) (n := 3760) (by decide) (by decide)
      (by omega) (by decide) (by decide) (stop _ 10)
  have hh := block (a := 470) (t := 16*p*400) (n := 1600*p)
    (by decide) (by decide) (by omega) (by decide : 10 ≤ 15050) (by decide)
    (show Plan p (16*p*400+1600*p) 3760 15050 10 by
      rw [show 16*p*400+1600*p = 8000*p by omega]; exact tail)
  have hr := ramp (by decide : 400 ≤ 400) (by omega) hh
  rw [show 16*p*400+(1600*p+3760) = 8000*p+3760 by omega,
    show 15050+1600*p*(7*470-3)+(7736*400+56*400^2)*p = 15050+17313600*p by omega] at hr
  exact hr

end Plan

end LogRank.Slope
