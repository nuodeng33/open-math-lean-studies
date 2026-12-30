module

public import LogRank.RibbonCut

/-! A single scale for a schedule of varying probe accuracies. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slope

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

/-- The sampling precision may vary with the stage. The monitored length
and the real dilation are fixed throughout the run. -/
structure Settings (p s B k : ℕ) (c : ℝ) : Prop extends Parameters p s B where
  many : 5000 ≤ p
  budget : 8000000*p ≤ k
  floor : 1000 ≤ c
  root : c^1000 = (s:ℝ)
  room : 8*(k:ℝ) ≤ c^1001
  price : (2:ℝ)^(256*k) ≤ (B:ℝ)
  reserve : 2^(8192*(34627200*p+3)) ≤ B
  cap : 2*(34627200*p)+1034 ≤ B
  length : lastLength (8001*p) k + lastLength (8001*p) k + 1 ≤ B
  count : 2*k*(8001*p) ≤ B

def up (k : ℕ) (c : ℝ) (z : X → Z → ℝ) : X → Z → ℝ :=
  c • ((2*(k:ℝ))^2 • (c^1002 • z))

namespace Settings

variable (h : Settings p s B k c)
include h

theorem order : 1 ≤ k := by have := h.budget;have := h.many;omega

theorem base : (B:ℝ) = c^(1000*p) := by rw [pow_mul,h.root,h.power,Nat.cast_pow]

theorem one : 1 ≤ c := le_trans (by norm_num) h.floor

theorem probe : 2*(k:ℝ) ≤ c^1001 :=
  le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) (by positivity)) h.room

theorem high : 2^40 ≤ B := Ribbon.high h.toParameters

end Settings

end LogRank.Slope
