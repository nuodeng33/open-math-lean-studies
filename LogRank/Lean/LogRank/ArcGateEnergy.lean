module

public import LogRank.ArcGateWide

/-! Automatic fourth-moment bounds for a stack, including the change to a smaller projection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

variable {N : ℕ} {t β : ℝ}

private theorem apply_bound {I U V : Type} [Fintype I] [Fintype U] [Fintype V]
    (N : ℕ) (X : U → (I → ℂ) → ℂ) {A : Matrix V (U × U) ℝ} {c : ℝ}
    (ha : PairCost A c) :
    vsq N (fun i g => applyC A (ct (fun p => X p g) (fun p => X p g)) i) ≤
      2*c*four N X := by
  have he : four N X = vsq N (fun (p : U × U) g => X p.1 g * X p.2 g) := by
    rw [vsq,Fintype.sum_prod_type]
    rfl
  rw [he,vsq_ce,vsq_ce,mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [mul_left_comm (2*c)]
  exact mul_le_mul_of_nonneg_left (complex_pairs ha
    (fun i => X i (coord g)) (fun i => X i (coord g))) (prob_nn g)

theorem wideJoined_bound (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hgg : G*G = G) (hgj : G*J = G) (he : B = G*Arc.link Z d*kronecker G G)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (r : ℝ) (f : Coef Z d) (s h : ℕ) :
    vsq N (wideJoined r G B J t f s h) ≤
      2*(65536*t^2)^h *
        four N (strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h) :=
  apply_bound N (strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h)
    (wideStack_cost (by positivity) (gate_cost hg hj hgg hgj he ht ht') h).pairs

theorem wideJoined_change (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hp : Moment.Contractive P) (sg : Gᵀ = G) (sj : Jᵀ = J) (sp : Pᵀ = P)
    (hgg : G*G = G) (hpp : P*P = P) (hgj : G*J = G) (hgp : G*P = G)
    (hpg : P*G = G) (hpj : P*J = P) (he : B = G*Arc.link Z d*kronecker G G)
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ β)
    (hm : PairCost (G*Arc.link Z d - G*Arc.link Z d*kronecker P P) β)
    (r : ℝ) (f : Coef Z d) (s h : ℕ) :
    vsq N (wideJoined r G B J t f s h - wideJoined r G B P t f s h) ≤
      2*((4*(65536*t^2))^h*β) *
        four N (strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h) := by
  let X := strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h
  have ha := gate_cost hg hj hgg hgj he ht.le ht'
  have hc := gate_cost hg hp hgg hgp he ht.le ht'
  have hd := gate_change hg hj hp hgg hgj hgp hpg hpj he ht.le ht' hb hm
  apply le_trans _ (apply_bound N X (wideStack_diff (by positivity) hb ha hc hd h))
  refine le_of_eq (congrArg (vsq N) ?_)
  funext y g
  rw [Pi.sub_apply,Pi.sub_apply,wideJoined_move sg hgg sp hpp sj hpg hgp hgj hpj ht,
    applyC_sub]
  rfl

end LogRank.Square.Fast.Arc
