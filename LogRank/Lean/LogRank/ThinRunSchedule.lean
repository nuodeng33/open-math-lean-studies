module

public import LogRank.QuadraticScaleFitBudget
public import LogRank.PrecisionRadix
public import LogRank.WeightTollBase

/-! Use lower initial precision and a longer plateau with bounded weight growth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ThinRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open QuadraticScale (gain powers unscale price)
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

/-- Start at time t, run j stages and decrease the price exponent from m to l. -/
inductive Run (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (t l : ℕ) : Run p t 0 l l
  | step {a t j m l : ℕ} (h₁ : 1 ≤ a) (h₂ : a ≤ 340)
      (hr : 7710000*a*p ≤ 120*(678000*p+4009*t)) (hm : 10 ≤ m) (hf : 16*a ≤ m+(gain a)+3)
      (rest : Run p (t+1) j m l) : Run p t (j+1) (m+(gain a)) l

namespace Run
variable {l i : ℕ}

theorem block (h₁ : 1 ≤ a) (h₂ : a ≤ 340) (hr : 7710000*a*p ≤ 120*(678000*p+4009*t))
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

theorem ramp (hi : i ≤ 330) (hm : 10000 ≤ m)
    (rest : Run p (16*p*i) j m l) :
    Run p 0 (16*p*i+j) (m+(928*i+64*i^2)*p) l := by
  induction i generalizing j m with
  | zero => simpa using rest
  | succ i ih =>
    have ha : 7710000*(10+i)*p ≤ 120*(678000*p+4009*(16*p*i)) := by
      nlinarith only [Nat.mul_le_mul_right p (by omega : i ≤ 330),Nat.zero_le p]
    rw [Nat.mul_succ] at rest
    have hh := block (by omega) (by omega) ha (by omega) (by unfold gain; omega) rest
    have hr := ih (by omega) (by omega) hh
    rw [Nat.mul_succ (16*p),Nat.add_assoc (16*p*i)]
    rw [show gain (10+i) = 62+8*i by unfold gain; omega] at hr
    convert hr using 1
    ring

/-- All levels 10 through 339 run for 16p stages. Finish the long part at 340. -/
theorem schedule (p : ℕ) :
    Run p 0 (7988*p+3760) (15050+14592856*p) 10 := by
  have tail : Run p (7988*p) 3760 15050 10 := by
    exact block (a := 1) (n := 3760) (by decide) (by decide)
      (by omega) (by decide) (by decide) (stop _ 10)
  have hh := block (a := 340) (t := 16*p*330) (n := 2708*p)
    (by decide) (by decide) (by omega) (by decide : 10 ≤ 15050) (by decide)
    (show Run p (16*p*330+2708*p) 3760 15050 10 by
      rw [show 16*p*330+2708*p = 7988*p by omega]; exact tail)
  have hr := ramp (by decide : 330 ≤ 330) (by omega) hh
  rw [show 16*p*330+(2708*p+3760) = 7988*p+3760 by omega,
    show 15050+2708*p*(gain 340)+(928*330+64*330^2)*p = 15050+14592856*p by
      rw [show gain 340=2702 by decide]; omega] at hr
  exact hr

end Run

end LogRank.ThinRun
