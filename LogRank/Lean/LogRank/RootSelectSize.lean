module

public import LogRank.RootSelectStep

/-! Explicit bounds on the loss of columns. A lower bound on each nonzero signal avoids spectral cutoffs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] {z : Matrix Y I ℝ} {S T : Finset Y}

theorem trace_identity (z : Matrix Y I ℝ) (S : Finset Y) :
    (StatePick.avg z S).trace = Moment.avg S (fun y => z y ⬝ᵥ z y) := by
  simpa only [Matrix.one_mul,one_mulVec,PairBand.quad] using
    (PairBand.trace_data z S (1 : Matrix I I ℝ)).symm

theorem one (hS : S.Nonempty) (hz : ∀ y ∈ S, 1 ≤ z y ⬝ᵥ z y) :
    1 ≤ value z S := by
  let W := view z S
  have he : 1 ≤ ∑ i, W.d i := by
    rw [W.sum_d,trace_identity]
    exact (Moment.avg_const hS 1).symm.le.trans (Moment.avg_mono hz)
  by_contra! hn
  change (∑ i, roots W i ^ 2) < 1 at hn
  have hu : (∑ i, W.d i) ≤ ∑ i, roots W i ^ 2 := by
    apply sum_le_sum
    intro i _
    have hp := (single_le_sum (f := fun i => roots W i ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ i)).trans hn.le
    have hr : roots W i ≤ 1 := by nlinarith
    rw [← cube W i,pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hr
  exact hn.not_ge (he.trans hu)

theorem ceiling (hS : S.Nonempty) (hz : ∀ y ∈ S, z y ⬝ᵥ z y ≤ l) :
    value z S ≤ Fintype.card I + l := by
  let W := view z S
  have he : (∑ i, W.d i) ≤ l := by
    rw [W.sum_d,trace_identity]
    exact (Moment.avg_mono hz).trans_eq (Moment.avg_const hS l)
  calc
    value z S ≤ ∑ i, (1+W.d i) := by
      apply sum_le_sum
      intro i _
      by_cases h : roots W i ≤ 1
      · exact (pow_le_one₀ (roots_nn W _) h).trans (le_add_of_nonneg_right (W.nn i))
      rw [← cube W i,pow_succ]
      nlinarith only [mul_nonneg (sq_nonneg (roots W i)) (sub_nonneg.mpr (le_of_not_ge h))]
    _ ≤ _ := by rw [sum_add_distrib]; simpa using add_le_add (le_refl (Fintype.card I:ℝ)) he

end LogRank.RootSelect
