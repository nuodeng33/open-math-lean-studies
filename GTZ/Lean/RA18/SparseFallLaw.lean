module

public import RA18.SparseFallAligned
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The same subunit error argument as for sparse contact families applies without unique row-test inversion. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess.Chart
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {T : Finset (Finset ι)} {P : Chart T A w}

namespace Barrier
variable (hyp : P.Barrier)
include hyp

theorem equal_card (he : P.Aligned) {J S : T} {i : ι}
    (hi : i ∈ P.supportSet J) (hs : i ∈ P.supportSet S) :
    (P.supportSet J).card = (P.supportSet S).card := by
  have hj := (P.mem_support J i).mp hi
  have hk := (P.mem_support S i).mp hs
  have h := P.reciprocal J S
  rw [P.sum_support he hj S,P.sum_support he hk J,P.bon S i hk,P.bon J i hj,
    mul_right_comm (1-w i) (P.F S i)] at h
  have ht := sub_pos.mpr (hyp.budget.lt i)
  have hv := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ht.ne' hj) hk) h
  exact_mod_cast hv

theorem prob
    (i : ι) : ∑ S, P.law i S = 1 := by
  have hp := sub_pos.mpr (hyp.budget.lt i)
  unfold law
  rw [← sum_div,hyp.mass_b i,div_self hp.ne']

theorem omission
    (i : ι) : (∑ S, if i ∈ P.supportSet S then 0 else P.law i S) = w i := by
  have hp := sub_pos.mpr (hyp.budget.lt i)
  have he (S) : (if i ∈ P.supportSet S then 0 else P.law i S) =
      P.law i S - (1-w i) * P.F S i ^ 2 := by
    simp only [P.mem_support]
    by_cases h : P.F S i = 0
    · simp [h]
    rw [ite_eq_left h,law,P.bon S i h]
    field_simp
    ring
  simp_rw [he]
  rw [sum_sub_distrib,hyp.prob,← mul_sum,hyp.hn i]
  ring

theorem identical (he : P.Aligned) {J : T} {i j : ι}
    (hi : i ∈ P.supportSet J) (hj : j ∈ P.supportSet J) : P.law i = P.law j := by
  have h := (P.mem_support J i).mp hi
  have k := (P.mem_support J j).mp hj
  have hp (l : ι) := sub_pos.mpr (hyp.budget.lt l)
  have hv : P.value J i = P.value J j := by
    have hu := he J i j h k J
    rw [P.bon J i h,P.bon J j k,mul_assoc,mul_assoc,← pow_two,← pow_two] at hu
    exact hu
  funext S
  have hs (l) : P.law l S * P.value J l = (P.B S l * P.F J l) ^ 2 := by
    have hx := hp l
    unfold law value
    field_simp
  apply mul_right_cancel₀ (show P.value J i ≠ 0 from
    (mul_pos (hp i) (sq_pos_of_ne_zero h)).ne')
  rw [hs i,hv,hs j,he J i j h k S]

theorem same_support (hr : ∀ J : T, J.val.card = r) (he : P.Aligned) {J S : T} {i : ι}
    (hi : i ∈ P.supportSet J) (hs : i ∈ P.supportSet S) :
    P.supportSet J = P.supportSet S := by
  have hp (R) : 0 ≤ P.law i R :=
    div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hyp.budget.lt i).le)
  have hl (j) (hj : j ∈ P.supportSet J ∪ P.supportSet S) : P.law i = P.law j := by
    rcases mem_union.mp hj with h|h
    · exact hyp.identical he hi h
    · exact hyp.identical he hs h
  have hs' : P.supportSet J ⊆ J.val := fun j h =>
    Classical.byContradiction fun hh => (P.mem_support J j).mp h (P.support J j hh)
  have hsub : P.supportSet S ⊆ P.supportSet J := by
    intro j hj
    let U := insert j (P.supportSet J)
    have hu : U.card ≤ r+1 := (card_insert_le j (P.supportSet J)).trans
      (Nat.add_le_add_right ((card_le_card hs').trans_eq (hr J)) _)
    have hm' (k) (hk : k ∈ U) : k ∈ P.supportSet J ∪ P.supportSet S := by
      rcases mem_insert.mp hk with rfl|h
      · exact mem_union_right _ hj
      · exact mem_union_left _ h
    obtain ⟨V,hv⟩ := simultaneous U P.supportSet (P.law i)
      hp (hyp.prob i) (hyp.budget.2 U hu) (fun k h => by
        rw [hl k (hm' k h),hyp.omission k])
    have ha := (subset_insert j (P.supportSet J)).trans hv
    have heq := eq_of_subset_of_card_le ha (hyp.equal_card he (ha hi) hi).le
    exact heq.symm ▸ hv (mem_insert_self j _)
  exact (eq_of_subset_of_card_le hsub (hyp.equal_card he hi hs).le).symm
end Barrier
end RA18.Weight.Excess.Chart
