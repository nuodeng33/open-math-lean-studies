module

public import LogRank.ArcDrift
public import LogRank.ArcGateCoupon

/-! Both the initial projected term and each nested change use the same estimate. -/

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


variable {Y b : ℝ}

theorem permit (hh : h ≤ k) (hp : 1 ≤ h) (hk : k ≤ d)
    (hr : 0 ≤ r) (hbig : Large d r) (hb : 0 ≤ b) (hY : 0 ≤ Y)
    (hy : ((d:ℝ)^2*r^4)^h * Y ≤ ((2:ℝ)^40)^h*X)
    (hz : η ≤ (mixedCoef r k h)^2 * (d:ℝ)^(h+h) *
      (2*((4*(65536*gap d h^2))^h*(32*b))) * Y) :
    (16777216:ℝ)^h * η ≤ b * X := by
  let A := (16777216:ℝ)^h * ((mixedCoef r k h)^2 * (d:ℝ)^(h+h) *
      (64*(4*(65536*gap d h^2))^h))
  have hA : 0 ≤ A := by unfold A; positivity
  have hd : 0 < d := by omega
  have hd₀ : (0:ℝ) < d := by positivity
  have hr₀ : 0 < r^2 := lt_of_lt_of_le (by positivity) hbig
  have hr₂ : 0 < r^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_pos hr₀ _
  have hs : 0 ≤ X :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (by positivity) hY).trans hy) (by positivity)
  have ha : A*((2:ℝ)^40)^h ≤ ((d:ℝ)^2*r^4)^h := by
    unfold A
    rw [mul_assoc (16777216^h:ℝ)]
    exact budget hp hh hk hr hbig
  have he : A * Y ≤ X := by
    apply le_of_mul_le_mul_right _ (show 0 < ((d:ℝ)^2*r^4)^h from by positivity)
    rw [mul_assoc,mul_comm Y]
    exact (mul_le_mul_of_nonneg_left hy hA).trans
      (by rw [← mul_assoc,mul_comm X];exact mul_le_mul_of_nonneg_right ha hs)
  apply (mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 16777216^h)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left he hb)
  unfold A
  exact le_of_eq (by ring)

def bridgeAt (v f : Coef Z d) (r : ℝ) (k h N j m : ℕ) :=
  wideCoupon r (G v N j) (bandMix v N j) (G v N m) (gap d h) f k h

theorem bridge_end (hf : DegreeLE f k) (hk : k+k = d) (hp : 1 ≤ h) (hh : h ≤ k)
    (hv : central v) (hj : j ≤ N) (r : ℝ) :
    bridgeAt v f r k h N j (N+1) = coupon r 1 (viewAt v N j) f k h := by
  rw [bridgeAt,G_end v (by omega : N < N+1)]
  exact wideCoupon_full (G_symm v N j) (G_sq v N j) (bandMix_symm hv hj)
    (gap_pos hp (by omega)) hf hk r h

end LogRank.Square.Fast.Arc
