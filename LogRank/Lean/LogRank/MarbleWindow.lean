module

public import LogRank.MarbleCap

/-! The two tight exponent comparisons for the twisted observer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Marble

open Real Finset Square.Fast.Brook
open scoped Classical
variable {K d h j N : ℕ} {J ρ ε δ b κ₀ κ₁ T t u : ℝ}

def pad (J : ℝ) := J / 100000

def phase (J t : ℝ) := 2*φ J t - 955/10000 * J

structure Window (K d h j N : ℕ) (J ρ ε δ b κ₀ κ₁ t : ℝ) : Prop where
  posK : 0 < K
  size : J = 1000 * Real.log (K:ℝ)
  large : 10000000 ≤ J
  height : (h:ℝ) ≤ J/10000000
  logd : Real.log ((d:ℝ)+1) ≤ J/10000000
  eps : Cap ε (-10*J)
  del : Cap δ (-2*J)
  err : Cap (1-ρ) (-(96/1000)*J)
  amp : Cap b 0
  left : Cap κ₀ 0
  right : κ₁ = exp (-(1/5)*J)
  index : (16:ℝ)^j ≤ 16*exp (3*J)
  last : 4*J ≤ bandTime (N+1)
  lo : 0 ≤ t
  hi : t ≤ 3/2*J

namespace Window

variable (x : Window K d h j N J ρ ε δ b κ₀ κ₁ t)
include x

theorem big : 1 ≤ pad J := by
  rw [pad]
  linarith only [x.large]

theorem pos : 0 ≤ J := by linarith only [x.large]

theorem pad_pos : 0 ≤ pad J := zero_le_one.trans x.big

theorem first : 2*t - 96/1000*J ≤ phase J t := by
  rcases le_total t (106/1000*J) with h|h
  · rw [phase,early h]
    linarith only [h,x.pos]
  rw [phase,late h]
  linarith only [h,x.pos]

theorem second : 4*t - 2/5*J ≤ phase J t := by
  rcases le_total t (106/1000*J) with h|h
  · rw [phase,early h]
    linarith only [h,x.pos]
  rw [phase,late h]
  linarith only [x.hi,x.pos]

theorem floor : -(1/10)*J ≤ phase J t := by
  rw [phase]
  linarith only [nonneg J x.lo,x.pos]

theorem pad_small : pad J ≤ J/100 := by
  rw [pad]
  linarith only [x.pos]

end Window

end LogRank.Marble
