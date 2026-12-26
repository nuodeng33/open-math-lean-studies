module

public import TR03.DualShift
public import TR03.DualUpdate
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Selection of a common weighted set for two real decompositions of the
identity. We use a double barrier as in the deterministic sparsification
argument of Boutsidis, Drineas and Magdon-Ismail (2011). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Dual
open Matrix Finset
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Sq ι} {B : Sq κ}

omit [DecidableEq ν] in
theorem step [Nonempty ι] [Nonempty κ]
    {X : Matrix ν ι ℝ} {Y : Matrix ν κ ℝ}
    (hx : Xᵀ*X=1) (hy : Yᵀ*Y=1)
    (ha : A.PosDef) (hb : B.PosDef) (hta : (A⁻¹).trace ≤ 3/4) (htb : (B⁻¹).trace ≤ 1/8) :
    ∃ i : ν, ∃ w : ℝ, 0 < w ∧
    (A-1+w • vecMulVec (X i) (X i)).PosDef ∧
    (B+(8:ℝ) • (1:Sq κ)-w • vecMulVec (Y i) (Y i)).PosDef ∧
    ((A-1+w • vecMulVec (X i) (X i))⁻¹).trace ≤ 3/4 ∧
    ((B+(8:ℝ) • (1:Sq κ)-w • vecMulVec (Y i) (Y i))⁻¹).trace ≤ 1/8 := by
  let L := (A-1)⁻¹
  let H := (B+(8:ℝ) • (1:Sq κ))⁻¹
  let a := L.trace - (A⁻¹).trace
  let b := (B⁻¹).trace - H.trace
  obtain ⟨hl,hl',hla⟩ := low_shift ha hta
  obtain ⟨hh,hh',hhb⟩ := high_shift hb htb
  let lo := fun i => q (L*L) (X i) / a - q L (X i)
  let up := fun i => q (H*H) (Y i) / b + q H (Y i)
  have hall : ∑ i, up i < ∑ i, lo i := by
    unfold up lo
    rw [sum_add_distrib,sum_sub_distrib,← sum_div,← sum_div,split_q hx,split_q hx,
        split_q hy,split_q hy]
    exact lt_of_le_of_lt hhb hla
  obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt hall
  have hp : 0 ≤ up i := add_nonneg (div_nonneg (q_two_nn hh.inv _) hh'.le) (q_nn hh.inv _)
  have ht := hp.trans_lt hi
  obtain ⟨he,he'⟩ := lower_update hl (X i) hl' ht (le_refl _)
  obtain ⟨hf,hf'⟩ := upper_update hh (Y i) hh' hi
  refine ⟨i,(lo i)⁻¹,inv_pos.mpr ht,he,hf,he'.trans ?_,hf'.trans ?_⟩
  · rw [sub_sub_cancel]
    exact hta
  · rw [add_sub_cancel]
    exact htb

end TR03.Dual
