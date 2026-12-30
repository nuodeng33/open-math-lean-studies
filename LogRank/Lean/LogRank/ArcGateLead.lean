module

public import LogRank.ArcGateCore

/-! Hilbert and separated-input estimates for the first-order cancellation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

variable {t β : ℝ}

theorem head_cost (hg : Moment.Contractive G) : Cost (G*Arc.link Z d) 8 := by
  simpa only [one_mul] using (cost_one hg).comp (link_cost Z d) zero_le_one

theorem loss_cost (hg : Moment.Contractive G) : Cost (loss G G) 32 := by
  intro x
  rw [loss,sub_mulVec]
  apply (en_diff _ _).trans
  linarith only [head_cost hg x,cost_restricted hg hg x]

theorem leading_cost (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hgg : G*G = G) (hgj : G*J = G) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Cost (core G J t - core G G t) (320*t^2) := by
  intro x
  rw [core_difference hgg hgj,add_mulVec,smul_mulVec,smul_mulVec]
  have hl := (loss_cost hg).comp
    ((cost_one hj).kron (patch_cost hg hj ht ht') zero_le_one) (by norm_num) x
  have hr := (loss_cost hg).comp
    ((cost_one hg).kron (cost_one hj) zero_le_one) (by norm_num) x
  rw [one_mul] at hl
  rw [one_mul,mul_one] at hr
  exact (two_terms ht ht' hl hr).trans_eq (by ring)

theorem leading_change (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hpg : P*G = G) (hpj : P*J = P) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : 0 ≤ β) (hm : PairCost (loss G P) β) :
    PairCost (core G J t - core G P t) (10*t^2*β) := by
  intro x y
  rw [core_difference hpg hpj,add_mulVec,smul_mulVec,smul_mulVec]
  have hl := pair_input hm (cost_one hj) (patch_cost hg hj ht ht') zero_le_one hb x y
  have hr := pair_input hm (cost_one hg) (cost_one hj) zero_le_one hb x y
  rw [one_mul] at hl
  rw [one_mul,mul_one] at hr
  exact two_terms ht ht' hl hr

end GateProof

end LogRank.Square.Fast.Arc
