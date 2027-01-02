module

public import LogRank.MarbleWindow

/-! Bound the polynomial factors at a common small scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Marble

open Real Finset Square.Fast.Brook
open scoped Classical
variable {K d h j N : ℕ} {J ρ ε δ b κ₀ κ₁ T t u : ℝ}

namespace Window

variable (x : Window K d h j N J ρ ε δ b κ₀ κ₁ t)
include x

theorem small {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 51) : Cap a (pad J) := by
  apply Cap.small ha
  rw [pad]
  linarith only [hb,x.large]

theorem base_pow {z : ℝ} {s : ℕ} (hz : 0 ≤ z) (hz' : z ≤ 51) (hs : s ≤ h) :
    Cap (z^s) (pad J) := by
  have he : Cap z 50 := Cap.small hz (by linarith only [hz'])
  refine (he.pow s).weak ?_
  rw [pad]
  linarith only [x.height,x.pos,show (s:ℝ) ≤ h by exact_mod_cast hs]

theorem power (s : ℕ) (hs : s ≤ h) : Cap ((4:ℝ)^s) (pad J) :=
  x.base_pow (by norm_num) (by norm_num) hs

theorem outer : Cap ((2:ℝ)^(15*h)) (pad J) := by
  have he : Cap 2 1 := Cap.small (by norm_num) (by norm_num)
  refine (he.pow (15*h)).weak ?_
  rw [pad]
  push_cast
  linarith only [x.height,x.pos]

theorem ht : (h:ℝ) ≤ pad J := by
  rw [pad]
  linarith only [x.height,x.pos]

theorem bound_h : Cap ((h:ℝ)+1) (pad J) :=
  Cap.small (by positivity) (by linarith only [x.ht])

theorem degree : Cap ((d:ℝ)+1) (pad J) := by
  apply Cap.log (by positivity)
  rw [pad]
  linarith only [x.logd,x.pos]

theorem root : Cap (√((h:ℝ)+1)) (pad J) := by
  apply x.bound_h.cut (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity)]
  nlinarith only [Nat.cast_nonneg (α := ℝ) h,sq_nonneg (h:ℝ)]

theorem prior : Cap (Flint.prior h) (3*pad J) := by
  have hp := x.base_pow (by norm_num : (0:ℝ) ≤ 16) (by norm_num) le_rfl
  exact (hp.sq.mul x.bound_h).weak (by linarith only)

theorem optic : Cap (Fold.opticScale h) (2*pad J) :=
  ((x.power h le_rfl).mul x.root).weak (by linarith only)

theorem norm : Cap (Rounds.normPrice d) (2*pad J) := by
  have he := (x.small (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul x.degree
  refine (he.cut (Rounds.normPrice_pos d).le ?_).weak (by linarith only)
  rw [Rounds.normPrice]
  linarith only [Nat.cast_nonneg (α := ℝ) d]

end Window

end LogRank.Marble
