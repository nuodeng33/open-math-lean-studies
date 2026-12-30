module

public import LogRank.ArcGateMove

/-! Only the changed merge is estimated on product vectors. The other merge acts on the full tensor. -/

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

variable {M N : Bi Z d} {b c : ℝ}

theorem pair_L (hg : Moment.Contractive G) (hm : PairCost M b) :
    PairCost (twist (pairL Z d) G M) b := by
  intro x y
  rw [twist_vec]
  apply ((cost_one hg).kron_head _ _).trans
  rw [one_mul,en_pair,en_prod x,sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hu := hm (fun a => x (i,a)) y
  rw [en_pair] at hu
  exact hu

theorem pair_R (hg : Moment.Contractive G) (hm : PairCost M b) :
    PairCost (twist (pairR Z d) G M) b := by
  intro x y
  rw [twist_vec]
  apply ((cost_one hg).kron_head _ _).trans
  rw [one_mul,en_pair,en_prod y,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hu := hm x (fun a => y (i,a))
  rw [en_pair] at hu
  exact hu

theorem pair_head (hm : PairCost M b) (hn : Cost N c) (hc : 0 ≤ c) :
    PairCost (twist (pairBoth Z d) M N) (c*b) := by
  intro x y
  rw [twist_vec]
  apply (hn.kron_tail _ _).trans
  rw [mul_assoc,en_pair,en_prod' x,en_prod' y,sum_mul_sum,Fintype.sum_prod_type]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hu := hm (fun a => x (a,i)) (fun a => y (a,j))
  rw [en_pair] at hu
  exact hu

theorem pair_tail (hm : Cost M c) (hn : PairCost N b) (hc : 0 ≤ c) :
    PairCost (twist (pairBoth Z d) M N) (c*b) := by
  intro x y
  rw [twist_vec]
  apply (hm.kron_head _ _).trans
  rw [mul_assoc,en_pair,en_prod x,en_prod y,sum_mul_sum,Fintype.sum_prod_type]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hu := hn (fun a => x (i,a)) (fun a => y (j,a))
  rw [en_pair] at hu
  exact hu

theorem pair_both (hm : Cost M 8) (hn : Cost N 8) (hd : PairCost (M-N) b) :
    PairCost (twist (pairBoth Z d) M M - twist (pairBoth Z d) N N) (32*b) := by
  intro x y
  rw [sub_mulVec]
  apply (en_tri _ (twist (pairBoth Z d) N M *ᵥ Moment.tens x y) _).trans
  rw [← sub_mulVec,← sub_mulVec,twist_subL,twist_subR]
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (pair_head hd hm (by norm_num) x y) (pair_tail hn hd (by norm_num) x y))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

end GateProof

end LogRank.Square.Fast.Arc
