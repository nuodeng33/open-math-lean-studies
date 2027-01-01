module

public import LogRank.FrostScale

/-! Regularizing the detector before evaluating independent inputs limits
the contribution from positions with a large single-letter response. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d p t a e r : ℕ}


def ridge (d t p : ℕ) : ℝ := (1/(t:ℝ)^((2*d+4)*p)) / 2

def slack (p : ℕ) : ℝ := 1/2^(p+1)

abbrev Words (H L : Type) (d a : ℕ) := Match.Words H L (length d*(d*a))

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}

def Smooth (Q : Matrix Z (H × L) ℝ) (d t a : ℕ)
    (P : Matrix (Words H L d a) (Words H L d a) ℝ) :=
  Shrink (detector d Q a)ᵀ (ridge d t (d*a)) P

theorem smooth_exists (h : 0 < t) (Q : Matrix Z (H × L) ℝ) (d a : ℕ) :
    ∃ P, Smooth Q d t a P := by
  exact shrink_exists _ (by unfold ridge; positivity)

theorem poly_fit {I J : Type} [Fintype I] [Fintype J]
    {D : Matrix J I ℝ} {P : Matrix I I ℝ} {z : I → ℝ} {k : J → ℝ}
    (hp : Shrink Dᵀ (ridge d t p) P) (hz : en z = 1)
    (he : en (Dᵀ *ᵥ k - z) ≤ 1/2^p)
    (hk : 1/(t:ℝ)^((2*d+4)*p) * en k ≤ 1/2^p) :
    en (z - Pᵀ *ᵥ z) + slack p * en z ≤ 2/2^p := by
  rw [hp.symmetric,hz,mul_one,slack,pow_succ _ p]
  have hsub : en (z-Dᵀ *ᵥ k) = en (Dᵀ *ᵥ k - z) := by
    rw [en_sub,en_sub,dotProduct_comm z]; ring
  have ht := hp.approx z k
  rw [hsub,ridge] at ht
  rw [show 1/((2:ℝ)^p*2) = 1/2^p/2 by ring]
  rw [show 2/(2:ℝ)^p = 2 * (1/2^p) by ring]
  rw [div_mul_eq_mul_div] at ht
  linarith only [ht,he,hk]

end LogRank.Frost
