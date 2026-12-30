module

public import LogRank.ArcGateIdentity
public import LogRank.ArcGateLead
public import LogRank.ArcGateChange

/-! The exact transformed shared slot and uniform estimates on every dial. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

open GateProof

theorem gate_cost {t : ℝ} (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hgg : G*G = G) (hgj : G*J = G) (he : B = G*Arc.link Z d*kronecker G G)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : Cost (tuned B G J t) (65536*t^2) := by
  have hu := first_cost Z d
  have hl := (leading_cost hg hj hgg hgj ht ht').comp (hu.kron hu zero_le_one)
    (by positivity)
  have hr := (head_cost hg).comp (mixedGate_cost hg hj ht ht') (by norm_num)
  intro x
  rw [tuned_eq hgg hgj he,sub_mulVec]
  apply (en_diff _ _).trans
  linarith only [hl x,hr x,show 0 ≤ t^2*en x from mul_nonneg (sq_nonneg _) (en_nn _)]

theorem gate_change {t β : ℝ} (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hp : Moment.Contractive P) (hgg : G*G = G) (hgj : G*J = G) (hgp : G*P = G)
    (hpg : P*G = G) (hpj : P*J = P) (he : B = G*Arc.link Z d*kronecker G G)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ β)
    (hm : PairCost (G*Arc.link Z d - G*Arc.link Z d*kronecker P P) β) :
    PairCost (tuned B G J t - tuned B G P t) (65536*t^2*β) := by
  intro x y
  have hu := first_cost Z d
  have hl := pair_input (leading_change hg hj hpg hpj ht ht' hb hm)
    hu hu zero_le_one (by positivity) x y
  have hr := mixedGate_change hg hj hp hgj hgp hpg hpj ht ht' hb hm x y
  have hh := (head_cost hg ((mixedGate G J t - mixedGate G P t) *ᵥ Moment.tens x y)).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 8))
  rw [mulVec_mulVec] at hh
  rw [tuned_eq hgg hgj he,tuned_eq hgg hgp he,sub_sub_sub_comm,← Matrix.sub_mul,
    sub_sub_sub_cancel_right,← Matrix.mul_sub,sub_mulVec]
  apply (en_diff _ _).trans
  have hw := en_nn (Moment.tens x y)
  linarith only [hl,hh,show 0 ≤ t^2*β*en (Moment.tens x y) by positivity]

end LogRank.Square.Fast.Arc
