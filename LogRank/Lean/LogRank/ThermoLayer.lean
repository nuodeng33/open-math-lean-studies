module

public import LogRank.ThermoShell

/-! Dyadic row layers and the final low-rate set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
    {T : Matrix I (V × Tape I h) ℝ} {ρ g : I → ℝ} {κ : V → ℝ}

theorem nonneg_load (hρ : ∀ i, 0 ≤ ρ i) (hg : ∀ i, ρ i ≤ 512*g i) :
    0 ≤ load d g q := by
  refine sum_nonneg fun i _ => mul_nonneg ?_ (sqMean_nn _)
  linarith only [hρ i,hg i]

theorem layer_charge (hρ : ∀ i, 0 ≤ ρ i) (hg : ∀ i, ρ i ≤ 512*g i)
    {a : ℝ} {S : Finset I} (hs : ∀ i ∈ S, a/2 ≤ ρ i) :
    a*(∑ i ∈ S, sqMean d (part i q)) ≤ 1024*(sqMean d q + load d g q) := by
  have h (i : I) : 0 ≤ g i := by linarith only [hρ i,hg i]
  refine le_trans (b := 1024 * load d g q) ?_
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqMean_nn _)) (by norm_num))
  rw [load,Finset.mul_sum,Finset.mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_)
  · refine sum_le_sum fun i hi => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs i hi,hg i]) (sqMean_nn _)
  · exact fun i _ _ => mul_nonneg (by norm_num) (mul_nonneg (h i) (sqMean_nn _))

theorem final_charge (hg : 0 ≤ load d g q) (hq : Within d q)
    {a : ℝ} (ha : 0 ≤ a) (hd : a*d ≤ 1) (S : Finset I) :
    a*(∑ i ∈ S, sqMean d (part i q)) ≤ 1024*(sqMean d q + load d g q) := by
  have hn := sqMean_nn (N := d) q
  calc
    _ ≤ a*(∑ i, sqMean d (part i q)) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sqMean_nn _) ha
    _ ≤ a*(d*sqMean d q) := mul_le_mul_of_nonneg_left (grad_le hq le_rfl) ha
    _ ≤ sqMean d q := by rw [← mul_assoc]; exact mul_le_of_le_one_left hn hd
    _ ≤ _ := by linarith only [hn,hg]

def low (ρ : I → ℝ) (a : ℝ) := univ.filter fun i => ρ i < a

def strip (ρ : I → ℝ) (a : ℝ) := univ.filter fun i => a/2 ≤ ρ i ∧ ρ i < a

omit [Fintype J] in
theorem split_low (T : Matrix I (V × J) ℝ) (ρ : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    mask (low ρ a) univ T =
      mask (strip ρ a) univ T + mask (low ρ (a/2)) univ T := by
  ext i j
  by_cases hi : a/2 ≤ ρ i
  · simp [mask,strip,low,hi,not_lt.mpr hi]
  have ht : ρ i < a/2 := not_le.mp hi
  have hl : ρ i < a := by linarith only [ht,ha]
  simp [mask,strip,low,hi,ht,hl]

end LogRank.Thermo
