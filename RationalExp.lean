module

public import MarginDecay
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-! Fully rational one-sided exponential bounds, including a convergence
lemma for moving rational arguments. Squashing the lower estimate on exp(−x)
bounds the logistic residual from below; reflection gives its upper bound.
The implementations are ordinary executable definitions. -/
open Filter
open scoped Topology
namespace MAIS.CoinLine.Cert

def expFloor (n : ℕ) (x : ℚ) : ℚ :=
  if n = 0 then 0 else (max 0 (1 + x/n))^n

theorem expFloor_nonneg (n : ℕ) (x : ℚ) : 0 ≤ expFloor n x := by
  unfold expFloor
  split
  · exact le_rfl
  · exact pow_nonneg (le_max_left _ _) _

theorem expFloor_le (n : ℕ) (x : ℚ) : (expFloor n x : ℝ) ≤ Real.exp x := by
  unfold expFloor
  split
  · simpa only [Rat.cast_zero] using (Real.exp_pos (x : ℝ)).le
  · next hn =>
    push_cast
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have he : (Real.exp ((x : ℝ) / n)) ^ n = Real.exp x := by
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hne]
    refine le_trans ?_ he.le
    apply pow_le_pow_left₀ (le_max_left _ _)
    exact max_le (Real.exp_pos _).le (by rw [add_comm]; exact Real.add_one_le_exp _)

theorem expFloor_limit {u : ℕ → ℚ} {x : ℝ}
    (hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => (expFloor n (u n) : ℝ)) atTop (𝓝 (Real.exp x)) := by
  have hd : Tendsto (fun n : ℕ => (u n : ℝ) / n) atTop (𝓝 0) :=
    hu.div_atTop tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => (n : ℝ) * ((u n : ℝ) / n)) atTop (𝓝 x) := by
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)).symm
  refine (Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => (u n : ℝ) / n) hq).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), (hd.const_add 1).eventually_const_lt
    (show (0 : ℝ) < 1 + 0 by norm_num)] with n hn hp
  unfold expFloor
  rw [if_neg hn.ne']
  push_cast
  rw [max_eq_right hp.le]

def floorRes (n : ℕ) (x : ℚ) : ℚ :=
  expFloor n (-x) / (1 + expFloor n (-x))

theorem floorRes_sound (n : ℕ) {r : ℚ} {x : ℝ} (hr : x ≤ r) :
    (floorRes n r : ℝ) ≤ Smooth.residual x := by
  have he : (expFloor n (-r) : ℝ) ≤ Real.exp (-x) :=
    (expFloor_le n _).trans (Real.exp_le_exp.mpr (by push_cast; exact neg_le_neg hr))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos x)] at he
  unfold floorRes Smooth.residual
  push_cast
  have hh : 0 ≤ (expFloor n (-r) : ℝ) := by exact_mod_cast expFloor_nonneg n (-r)
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

theorem floorRes_limit {u : ℕ → ℚ} {x : ℝ}
    (hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => (floorRes n (u n) : ℝ)) atTop (𝓝 (Smooth.residual x)) := by
  have h := expFloor_limit (u := fun n => -u n) (x := -x) (by simpa only [Rat.cast_neg] using hu.neg)
  have hr : Real.exp (-x) / (1 + Real.exp (-x)) = Smooth.residual x := by
    rw [Real.exp_neg]
    unfold Smooth.residual
    field_simp
    ring
  rw [← hr]
  have hd := h.div (h.const_add 1) (by positivity)
  change Tendsto (fun n => (expFloor n (-u n) : ℝ) / (1 + (expFloor n (-u n) : ℝ)))
    atTop (𝓝 (Real.exp (-x) / (1 + Real.exp (-x)))) at hd
  simpa [floorRes] using hd

def ceilRes (n : ℕ) (x : ℚ) : ℚ := 1 - floorRes n (-x)

theorem reflect_residual (x : ℝ) : 1 - Smooth.residual (-x) = Smooth.residual x := by
  simp only [Smooth.residual, Real.exp_neg]
  field_simp
  ring

theorem ceilRes_sound (n : ℕ) {r : ℚ} {x : ℝ} (hr : (r : ℝ) ≤ x) :
    Smooth.residual x ≤ (ceilRes n r : ℝ) := by
  rw [← reflect_residual x]
  unfold ceilRes
  push_cast
  exact sub_le_sub_left (floorRes_sound n (by push_cast; exact neg_le_neg hr)) _

theorem ceilRes_limit {u : ℕ → ℚ} {x : ℝ}
    (hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => (ceilRes n (u n) : ℝ)) atTop (𝓝 (Smooth.residual x)) := by
  rw [← reflect_residual x]
  simpa [ceilRes] using (floorRes_limit (u := fun n => -u n)
    (x := -x) (by simpa using hu.neg)).const_sub 1

#print axioms floorRes_limit
#print axioms ceilRes_sound
end MAIS.CoinLine.Cert
