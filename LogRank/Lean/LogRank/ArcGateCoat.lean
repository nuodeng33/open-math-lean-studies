module

public import LogRank.ArcGateEnergy

/-! Covering and adjoining the marked positions costs one fixed power per position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

variable {s h N : ℕ} {t β : ℝ}

theorem wideCoat_bound (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hgg : G*G = G) (hgj : G*J = G) (he : B = G*Arc.link Z d*kronecker G G)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (r : ℝ) (f : Coef Z d)
    (hn : s+s+h+h ≤ N) :
    sqMean N (coat (wideJoined r G B J t f s h)) ≤
      (N:ℝ)^(h+h) * (2*(65536*t^2)^h) *
        four N (strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h) := by
  apply (coat_bound hn (wideJoined_form r G B J t f s h)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (wideJoined_bound hg hj hgg hgj he ht ht' r f s h) (by positivity)

theorem wideCoat_change (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hp : Moment.Contractive P) (sg : Gᵀ = G) (sj : Jᵀ = J) (sp : Pᵀ = P)
    (hgg : G*G = G) (hpp : P*P = P) (hgj : G*J = G) (hgp : G*P = G)
    (hpg : P*G = G) (hpj : P*J = P) (he : B = G*Arc.link Z d*kronecker G G)
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ β)
    (hm : PairCost (G*Arc.link Z d - G*Arc.link Z d*kronecker P P) β)
    (r : ℝ) (f : Coef Z d)
    (hn : s+s+h+h ≤ N) :
    sqMean N (coat (wideJoined r G B J t f s h) - coat (wideJoined r G B P t f s h)) ≤
      (N:ℝ)^(h+h) * (2*((4*(65536*t^2))^h*β)) *
        four N (strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h) := by
  let X := wideJoined r G B J t f s h
  let Y := wideJoined r G B P t f s h
  have ha : coat X - coat Y = coat (X-Y) := by
    funext g
    simp only [Pi.sub_apply,coat,cover,mul_sub,sum_sub_distrib]
  have hx (i) : Form (s+s) ((X-Y) i) :=
    (wideJoined_form r G B J t f s h i).sub (wideJoined_form r G B P t f s h i)
  rw [ha]
  apply (coat_bound hn hx).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (wideJoined_change hg hj hp sg sj sp hgg hpp hgj hgp hpg hpj he ht ht' hb hm r f s h)
    (by positivity)

end LogRank.Square.Fast.Arc
