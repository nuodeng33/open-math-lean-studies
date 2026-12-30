module

public import LogRank.ArcGateEvaluate
public import LogRank.ArcGatePair
public import LogRank.ArcGateRestrict

/-! For each of the three components only a separated-input estimate on one factor is used. -/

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

theorem diffL (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hpg : P*G = G) (hpj : P*J = P) (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ β)
    (hm : PairCost (G*Arc.link Z d - G*Arc.link Z d*kronecker P P) β) :
    PairCost (partL G J t - partL G P t) (4*β) := by
  rw [partL,partL,twist_subR]
  have hu := pair_restricted P J (patch G J t) hm (cost_one hj)
    (patch_cost hg hj ht ht') zero_le_one hb
  rw [hpj,patch_left hpg hpj,one_mul,mul_comm β] at hu
  exact pair_L hg hu

theorem diffR (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hpg : P*G = G) (hpj : P*J = P) (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ β)
    (hm : PairCost (G*Arc.link Z d - G*Arc.link Z d*kronecker P P) β) :
    PairCost (partR G J t - partR G P t) (4*β) := by
  rw [partR,partR,twist_subR]
  have hu := pair_restricted P (patch G J t) J hm
    (patch_cost hg hj ht ht') (cost_one hj) (by norm_num) hb
  rw [hpj,patch_left hpg hpj,mul_one,mul_comm β] at hu
  exact pair_R hg hu

theorem diffBoth (hg : Moment.Contractive G) (hj : Moment.Contractive J)
    (hp : Moment.Contractive P) (hpj : P*J = P) (hb : 0 ≤ β)
    (hm : PairCost (G*Arc.link Z d - G*Arc.link Z d*kronecker P P) β) :
    PairCost (partBoth G J - partBoth G P) (32*β) := by
  have hu := pair_restricted P J J hm (cost_one hj) (cost_one hj) zero_le_one hb
  rw [hpj,one_mul,mul_one] at hu
  exact pair_both (cost_restricted hg hj) (cost_restricted hg hp) hu

end GateProof

end LogRank.Square.Fast.Arc
