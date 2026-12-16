import MAISO4Pad
import MAISO4Block

/-! # Exactly which dense three-feature assertion remains
A small circuit at an optimum in any width would *exhibit* a genuine
dense three-feature violation with the stated positive margin. This
reduction does not assert the separate dense lower-bound certificate. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



def B₄ : ℝ := 1/12 - 272/1000000

def DenseThree : Prop :=
  ∀ (n : ℕ) (U : Net n 3) (a z : X 3), U.mulVec z = 0 → (∑ i, z i ^ 2) = 1 →
    B₄ ≤ tiedRisk 0 U a

theorem dense_lower (W : Net n m) (b : X m) (hS : 0 ≤ S) (hu : S ≤ 1) :
    (1-S)^m * tiedRisk 0 W b ≤ tiedRisk S W b := by
  rw [tied_total,tied_total,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ =>
    all_active_integral_le hS hu (err_cont _ _ _) fun _ => sq_nonneg _

theorem certified_margin (hS : 0 ≤ S) (hu : S ≤ 1/16000) :
    1073/12960 + 4*S + 103253/40500000000 ≤ (1-S)^3 * B₄ := by
  have h1 : 1-3*S ≤ (1-S)^3 := by nlinarith only [mul_nonneg (sq_nonneg S) (show 0 ≤ 3-S by linarith)]
  unfold B₄
  linarith

theorem small_forces_dense_violation (hn : 3 ≤ n) (hm : m = n+1)
    (hS : 0 ≤ S) (hu : S ≤ 1/16000) {W : Net n m} {b : X m}
    (h : optimum S 1 W b) (z : X m) (hz : nullLine W z) (hk : supportSize z ≤ 3) :
    ∃ U : Net n 3, ∃ a w : X 3,
      U.mulVec w = 0 ∧ (∑ i, w i ^ 2) = 1 ∧ tiedRisk 0 U a + 103253/40500000000 ≤ B₄ := by
  have hu' : S < 1 := by linarith
  have hp := proposition2 (by omega : n < m) hS hu' zero_le_one h
  have hd : detachable W b S z := ⟨hz.1,hz.2.1,
    fun i hi => (hp.2 i).2.1.mp (supported_columns hz i hi)⟩
  obtain ⟨U,a,w,hU,hw,he⟩ := reduce_three (by omega : 3 ≤ m) hS hu' hd hk
  have htrial : tiedRisk S U a ≤ 1073/12960 + 4*S :=
    he.symm.trans_le (h.2.trans_le (trial_bound_all hn hm hS hu'))
  have hg := dense_lower U a hS hu'.le
  have h3 : (1-S)^3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  refine ⟨U,a,w,hU,hw,le_of_mul_le_mul_left ?_ (pow_pos (sub_pos.mpr hu') 3)⟩
  linarith [certified_margin hS hu]

theorem circuit_ge_four_of_dense (h3 : DenseThree) (hn : 3 ≤ n) (hm : m = n+1)
    (hS : 0 ≤ S) (hu : S ≤ 1/16000) {W : Net n m} {b : X m}
    (h : optimum S 1 W b) (z : X m) (hz : nullLine W z) : 4 ≤ supportSize z := by
  by_contra! hk
  obtain ⟨U,a,w,hU,hw,he⟩ := small_forces_dense_violation hn hm hS hu h z hz (by omega)
  linarith [h3 n U a w hU hw]

#print axioms certified_margin
#print axioms small_forces_dense_violation
#print axioms circuit_ge_four_of_dense

end
end MAIS.O4.Rank
