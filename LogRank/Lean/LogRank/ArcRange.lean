module

public import LogRank.ArcIncrements

/-! Budget both the initial contribution and the difference of consecutive spectral cutoffs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {L u ξ : ℝ} {P : Op Z d}


def Ready (v f : Coef Z d) (r : ℝ) (k h N j m : ℕ) : Prop :=
  ((d:ℝ)^2*r^4)^h *
    four d (strokes r (bundle Z d * dial (G v N j) (G v N m) (gap d h)⁻¹)
      (viewAt v N j) f (k-h) h) ≤
      ((2:ℝ)^40)^h * energy r (viewAt v N m) f k d

theorem direct (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k=d) (hr : 0 ≤ r)
    (hbig : Large d r) (he : Ready v f r k h N j j) :
    (16777216:ℝ)^h * sqMean d (bridgeAt v f r k h N j j) ≤
      energy r (viewAt v N j) f k d := by
  have hd : h ≤ d := by omega
  have hg := G_short v N j
  have h₁ := G_sq v N j
  have ht := wideCoupon_bound hg hg h₁ h₁ (show bandMix v N j = _ from rfl)
    (gap_pos hp hd).le (gap_small hd) r f hh hk.le
  apply le_trans _ (one_mul _).le
  apply permit hh hp (by omega) hr hbig zero_le_one (four_nn _ _) he
  apply ht.trans
  rw [mul_one]
  apply mul_le_mul_of_nonneg_right _ (four_nn _ _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)) _).trans
    (le_mul_of_one_le_right (by positivity) (by norm_num))

theorem update (hp : 1 ≤ h) (hh : h ≤ k) (hk : k+k=d) (hr : 0 ≤ r)
    (hbig : Large d r) (he : Ready v f r k h N j (m+1))
    (hv : central v) (hj : j ≤ N) (hjm : j ≤ m) :
    (16777216:ℝ)^h * sqMean d (bridgeAt v f r k h N j (m+1) - bridgeAt v f r k h N j m) ≤
      (reg m*(amp j)^2) * energy r (viewAt v N (m+1)) f k d := by
  have hd : h ≤ d := by omega
  have hg := reg_pos m
  apply permit hh hp (by omega) hr hbig (by positivity) (four_nn _ _) he
  apply wideCoupon_change (G_short v N j) (G_short v N (m+1)) (G_short v N m)
    (G_symm _ _ _) (G_symm _ _ _) (G_symm _ _ _) (G_sq _ _ _) (G_sq _ _ _)
    (G_nested' _ _ (by omega)) (G_nested' _ _ hjm) (G_nested _ _ hjm)
    (G_nested' _ _ (Nat.le_succ m)) rfl (gap_pos hp hd) (gap_small hd)
    (by positivity) _ r f hh hk.le
  rw [← mul_assoc]
  exact G_change hv hj m

end LogRank.Square.Fast.Arc
