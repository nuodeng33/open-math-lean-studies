module

public import RankCompetition.NR01.TransferSweepCount

/-! Above twenty-seven labels the golden-ratio estimate alone
handles the full interval of cuts between one and two thirds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open Odd.Slice

def third (r : ℕ) :=
  2 * ((81/50:ℝ)^(2*r/3) + (81/50:ℝ)^(r-2*r/3))

lemma third_step (r : ℕ) : third (r+6) ≤ 8 * third r := by
  rw [third,third,
    show 2*(r+6)/3=2*r/3+4 by omega,
    show r+6-(2*r/3+4)=r-2*r/3+2 by omega,pow_add,pow_add,
    mul_left_comm (8:ℝ),mul_add (8:ℝ)]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply add_le_add
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma third_bound (r : ℕ) (hr : 28 ≤ r) : (third r)^2 ≤ 2^r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h : r ≤ 33
    · interval_cases r <;> norm_num [third]
    let m := r-6
    have hm : 28 ≤ m := by unfold m;omega
    have he := ih m (by unfold m;omega) hm
    rw [show r=m+6 by unfold m;omega]
    apply (pow_le_pow_left₀ (by unfold third;positivity) (third_step m) 2).trans
    rw [mul_pow,pow_add]
    linarith only [he]

theorem golden_space (I : Type*) [Fintype I] :
    SpaceBound I ⌊goldenRatio^Fintype.card I⌋₊ := by
  intro W b
  apply Nat.le_floor
  simpa only [card_univ] using
    (vertices_reversible W b).golden (B := univ) (fun _ => subset_univ _)

lemma third_capacity {n a b : ℕ} (hr : 28 ≤ a+b)
    (ha : 3*a ≤ 2*(a+b)) (hb : 3*b ≤ 2*(a+b))
    (hc : n+2 ≤ 2 * (⌊goldenRatio^a⌋₊ + ⌊goldenRatio^b⌋₊)) :
    8*n^2 ≤ (8+(a+b)%2)*2^(a+b) := by
  have hp := goldenRatio_pos
  have ht : goldenRatio ≤ 81/50 := golden_upper.trans (by norm_num)
  have hh : (n:ℝ) ≤ 2 * ((⌊goldenRatio^a⌋₊ : ℝ) + (⌊goldenRatio^b⌋₊ : ℝ)) :=
    by exact_mod_cast (show n ≤ 2 * (⌊goldenRatio^a⌋₊ + ⌊goldenRatio^b⌋₊) by omega)
  have he : (n:ℝ) ≤ third (a+b) := by
    apply hh.trans
    unfold third
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    exact (add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))).trans
      ((golden_extreme a b (2*(a+b)/3) (by omega) (by omega) (by omega)).trans
        (add_le_add (pow_le_pow_left₀ hp.le ht _) (pow_le_pow_left₀ hp.le ht _)))
  have hv := (pow_le_pow_left₀ (by positivity) he 2).trans (third_bound (a+b) hr)
  exact Nat.mul_le_mul (by omega) (by exact_mod_cast hv)

end RankCompetition.NR01.Transfer.Fibers
