module

public import LogRank.ArcGateCoat

/-! The full corrected coupon is unchanged. Restriction and nested changes use the same marked array. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

variable {k h N : ℕ} {t β : ℝ}

def wideCoupon (r : ℝ) (G : Op Z d) (B : Bi Z d) (J : Op Z d)
    (t : ℝ) (f : Coef Z d) (k h : ℕ) (g : Option (Key Z d) → ℂ) :=
  (mixedCoef r k h:ℂ) * coat (wideJoined r G B J t f (k-h) h) g

theorem wideCoupon_full (hg : Gᵀ = G) (hgg : G*G = G)
    (hb : ∀ i a b, B i (a,b) = B i (b,a)) (ht : 0 < t)
    (hf : DegreeLE f k) (hd : k+k = d) (r : ℝ) (h : ℕ) :
    wideCoupon r G B 1 t f k h = coupon r 1 (bent B * G) f k h := by
  funext g
  rw [wideCoupon,coupon,left_wide hg hgg hb ht hf hd]

theorem wideCoupon_bound (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hgg : G*G = G) (hgj : G*J = G) (he : B = G*Arc.link Z d*kronecker G G)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (r : ℝ) (f : Coef Z d)
    (hh : h ≤ k) (hk : k+k ≤ N) :
    sqMean N (wideCoupon r G B J t f k h) ≤
      (mixedCoef r k h)^2 * (N:ℝ)^(h+h) * (2*(65536*t^2)^h) *
        four N (strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f (k-h) h) := by
  have hu := wideCoat_bound hg hj hgg hgj he ht ht' r f
    (by omega : k-h+(k-h)+h+h ≤ N)
  unfold wideCoupon
  rw [sqMean_smul]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by ring)

theorem wideCoupon_change (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hp : Moment.Contractive P) (sg : Gᵀ = G) (sj : Jᵀ = J) (sp : Pᵀ = P)
    (hgg : G*G = G) (hpp : P*P = P) (hgj : G*J = G) (hgp : G*P = G)
    (hpg : P*G = G) (hpj : P*J = P) (he : B = G*Arc.link Z d*kronecker G G)
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ β)
    (hm : PairCost (G*Arc.link Z d - G*Arc.link Z d*kronecker P P) β)
    (r : ℝ) (f : Coef Z d)
    (hh : h ≤ k) (hk : k+k ≤ N) :
    sqMean N (wideCoupon r G B J t f k h - wideCoupon r G B P t f k h) ≤
      (mixedCoef r k h)^2 * (N:ℝ)^(h+h) * (2*((4*(65536*t^2))^h*β)) *
        four N (strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f (k-h) h) := by
  let X := coat (wideJoined r G B J t f (k-h) h)
  let Y := coat (wideJoined r G B P t f (k-h) h)
  have hc : wideCoupon r G B J t f k h - wideCoupon r G B P t f k h =
      fun g => (mixedCoef r k h : ℂ) * (X-Y) g := by
    funext g
    rw [Pi.sub_apply,wideCoupon,wideCoupon,Pi.sub_apply,mul_sub]
  have hu := wideCoat_change hg hj hp sg sj sp hgg hpp hgj hgp hpg hpj he ht ht' hb hm
    r f (by omega : k-h+(k-h)+h+h ≤ N)
  rw [hc,sqMean_smul]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by ring)

end LogRank.Square.Fast.Arc
