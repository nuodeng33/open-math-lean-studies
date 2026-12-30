module

public import LogRank.BrookRunGain
public import LogRank.PrecisionRadix
public import LogRank.WeightTollBase

/-! Rounding a ramp of 179 distinct levels and filling the remaining stages at level 185. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BrookRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c A : ℝ}
set_option exponentiation.threshold 66000


/-- Start at time t, run j stages and decrease the price exponent from m to l. -/
inductive Run (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (t l : ℕ) : Run p t 0 l l
  | step {a t j m l : ℕ} (h₁ : 1 ≤ a) (h₂ : a ≤ 185)
      (hr : 7710000*a*p ≤ 120*(386000*p+2207*t)) (hm : 10 ≤ m) (hf : 16*a ≤ m+(gain a)+3)
      (rest : Run p (t+1) j m l) : Run p t (j+1) (m+(gain a)) l

namespace Run
variable {l i : ℕ}

theorem block (h₁ : 1 ≤ a) (h₂ : a ≤ 185) (hr : 7710000*a*p ≤ 120*(386000*p+2207*t))
    (hm : 10 ≤ m) (hf : 16*a ≤ m+(gain a)+3)
    (rest : Run p (t+n) j m l) :
    Run p t (n+j) (m+n*(gain a)) l := by
  induction n generalizing t with
  | zero => simpa using rest
  | succ n ih =>
    rw [Nat.succ_add,Nat.succ_mul,← Nat.add_assoc]
    rw [show t+(n+1) = t+1+n by omega] at rest
    apply step h₁ h₂ hr (by omega) (by omega)
    exact ih (by omega) rest

theorem ramp (hb : 64250*p ≤ 2207*b) (hi : i ≤ 179) (hm : 10000 ≤ m)
    (rest : Run p (b*i) j m l) :
    Run p 0 (b*i+j) (m+(34*i+4*i^2)*b) l := by
  induction i generalizing j m with
  | zero => simpa using rest
  | succ i ih =>
    have ha : 7710000*(6+i)*p ≤ 120*(386000*p+2207*(b*i)) := by
      nlinarith only [Nat.mul_le_mul_right i hb,Nat.zero_le p]
    rw [Nat.mul_succ] at rest
    have hh := block (by omega) (by omega) ha (by omega) (by unfold gain; omega) rest
    have hr := ih (by omega) (by omega) hh
    rw [Nat.mul_succ (b),Nat.add_assoc (b*i)]
    rw [show gain (6+i) = 38+8*i by unfold gain; omega] at hr
    convert hr using 1
    ring

/-- The last 3760 stages are at precision one so that the threshold on the
input price remains valid through the end of the run. -/
theorem schedule (hp : 5000 ≤ p) :
    ∃ m ≥ 15050+7829144*p, Run p 0 (7879*p+3760) m 10 := by
  let b := 2912*p/100
  let n := 7879*p-b*179
  have hb : 64250*p ≤ 2207*b := by unfold b; omega
  have hn : b*179+n = 7879*p := by unfold n b;omega
  have tail : Run p (7879*p) 3760 15050 10 := by
    exact block (a := 1) (n := 3760) (by decide) (by decide)
      (by omega) (by decide) (by decide) (stop _ 10)
  have hh := block (a := 185) (t := b*179) (n := n)
    (by decide) (by decide) (by omega) (by decide : 10 ≤ 15050) (by decide)
    (show Run p (b*179+n) 3760 15050 10 by rw [hn]; exact tail)
  have hr := ramp hb (by decide : 179 ≤ 179) (by omega) hh
  rw [← Nat.add_assoc,hn] at hr
  refine ⟨_,?_,hr⟩
  rw [show gain 185 = 1470 by decide]
  unfold n b
  omega

end Run

end LogRank.BrookRun
