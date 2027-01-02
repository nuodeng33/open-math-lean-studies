module

public import LogRank.ScoriaBarrier
public import LogRank.Marble

/-! For the specified slope schedule a large peak occurs before three halves of the precision horizon. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Scoria

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica Set Kelvin
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u f : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ X c e : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j} {φ : ℝ → ℝ}

variable {J : ℝ}

def threshold (J : ℝ) := exp (-(209/400)*J)

theorem fourth_threshold (J : ℝ) : threshold J ^ 4 = exp (-(209/100)*J) := by
  rw [threshold,← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem sixth (hJ : 10000000 ≤ J) : exp (-(2095/1000)*J) ≤ threshold J^4/6 := by
  rw [fourth_threshold,le_div_iff₀ (by norm_num : (0:ℝ) < 6)]
  have hu : (6:ℝ) ≤ exp (J/200) := by linarith only [add_one_le_exp (J/200),hJ]
  exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

theorem early_peak (hJ : 10000000 ≤ J) (hh : (h:ℝ) ≤ J/10000000)
    (he : η ≤ 1/1000) (hc : c ≤ 1/100) (hT : bandTime (N+1) ≤ 4*J+4)
    (ht : t ∈ Icc 0 (bandTime (N+1)))
    (hv : threshold J ^ 4 < exp (-2 * Marble.φ J t +
      (8*η*(bandTime (N+1)-t) + (6*c*h+18*h)))) : t < 3/2*J := by
  rw [fourth_threshold,exp_lt_exp] at hv
  by_contra! hl
  rw [Marble.late (by linarith only [hJ,hl])] at hv
  have ha := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ht.2)
  have hb := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) h)
  linarith only [hJ,hh,hT,ha,hb,hv,hl]

structure Window (K d h j N : ℕ) (J ρ ε δ b κ₀ κ₁ : ℝ) : Prop where
  positive : 0 < K
  logK : J = 1000 * log (K:ℝ)
  large : 10000000 ≤ J
  degree : (h:ℝ) ≤ J/10000000
  original : log ((d:ℝ)+1) ≤ J/10000000
  precision : 0 ≤ ε ∧ ε ≤ exp (-10*J)
  cutoff : 0 ≤ δ ∧ δ ≤ exp (-2*J)
  angle : 0 ≤ 1-ρ ∧ 1-ρ ≤ exp (-(96/1000)*J)
  amp : 0 < b ∧ b ≤ 1
  first : 0 < κ₀ ∧ κ₀ ≤ 1
  second : κ₁ = exp (-(1/5)*J)
  index : (16:ℝ)^j ≤ 16*exp (3*J)
  horizon : 4*J ≤ bandTime (N+1) ∧ bandTime (N+1) ≤ 4*J+4

end LogRank.Scoria
