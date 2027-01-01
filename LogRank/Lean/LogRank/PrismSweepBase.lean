module

public import LogRank.PrismLift
public import LogRank.FrostSupport
public import LogRank.PaneFlowRegular

/-! One budget for simultaneous ordinary and directed tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismSweep

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q r d p t : ℕ}

variable {H I J L Z Y : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {U V T : Finset Y}
    {A : Y → Matrix H I ℝ} {R : Y → Matrix H J ℝ}

structure Room (K e q r d p t : ℕ) : Prop where
  large : 2 ≤ K
  directed : 2*q+2400 ≤ e
  second : r ≤ K^q
  first : r ≤ t^p
  scale : Frost.Scale d p t
  probe : K^4000 ≤ t^(4*d+30)

def fee (K d t : ℕ) : ℝ :=
  4 * ((t:ℝ)^(4*d+8) + (K:ℝ)^210000)

def width (r d t : ℕ) := 4 * MatchScale.cutWidth r d t

def scale (d t : ℕ) : ℝ := 2 * MatchScale.cutScale d t

def both (U : Finset Y) (A : Y → Matrix H I ℝ) (R : Y → Matrix H J ℝ)
    (S : Matrix L I ℝ) (K d t : ℕ) :=
  U.filter fun i => opLE (A i * Sᵀ) ((t^d:ℕ):ℝ)⁻¹ ∧
    opLE ((R i)ᵀ * (A i * Sᵀ)) (2/(K:ℝ)^1200)

theorem Room.pos (h : Room K e q r d p t) : 0 < K := by have := h.large; omega

theorem Room.room (h : Room K e q r d p t) :
    MatchScale.Room d (p*(8*d)+2*d*(8*d)) t := by
  obtain ⟨b,hbt,hb⟩ := h.scale
  exact Frost.raise_base hb ((Frost.power_ge hb).trans_eq hbt.symm)

theorem Room.fee_gt (h : Room K e q r d p t) : 1 < fee K d t := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast h.pos
  have hp : 1 ≤ (K:ℝ)^210000 := one_le_pow₀ hk
  unfold fee
  linarith only [hp,show 0 ≤ (t:ℝ)^(4*d+8) by positivity]

theorem width_pos (r d : ℕ) (ht : 0 < t) : 0 < width r d t :=
  Nat.mul_pos (by decide) (MatchScale.cut_width_pos r d ht)

theorem scale_pos (ht : 0 < t) : 0 < scale d t :=
  mul_pos (by norm_num) (MatchScale.cut_scale_pos ht)

theorem width_charge (r d : ℕ) (ht : 0 < t) :
    ((scale d t)^2)⁻¹ + (width r d t:ℝ)⁻¹ * (r:ℝ) ≤ ((t:ℝ)^(4*d+30))⁻¹ / 4 := by
  rw [width,scale,Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_inv,mul_inv]
  linarith only [MatchScale.cut_rank_charge r d ht]

end LogRank.PrismSweep
