module

public import ReverseBounds.Quarter

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section


open Filter SecondTerm AlgebraicBoundary
open scoped Topology

def signal (m : ℕ) (r : ℝ) := (m:ℝ)^2 / ((m:ℝ)^2-r) - T m - V m

theorem small_overhead {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, (9:ℝ)*m ≤ δ*scale m := by
  have hh := (BudgetAsymptotics.Segment.negligible_power 2).eventually
    (gt_mem_nhds (show 0 < δ/9 by positivity))
  filter_upwards [large_eventually,hh] with m hm hs
  have h := (div_lt_iff₀ (by exact_mod_cast hm.positive : 0 < (m:ℝ))).mp hs
  rw [scale,←mul_div_assoc,le_div_iff₀ (pow_pos hm.t_pos 2)]
  linarith only [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) m)]

theorem small_second (C : ℝ) :
    Tendsto (fun m => (V m+C)^2/T m) atTop (𝓝 0) := by
  have v1 : Tendsto (fun m => V m/T m) atTop (𝓝 0) := by
    simpa only [V,Function.comp_def,pow_one,one_mul,add_zero] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp T_atTop
  have v2 : Tendsto (fun m => V m^2/T m) atTop (𝓝 0) := by
    simpa only [V,Function.comp_def,one_mul,add_zero] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 2 one_ne_zero).comp T_atTop
  have t := (v2.add (v1.mul_const (2*C))).add
    ((tendsto_const_nhds (x := C^2)).div_atTop T_atTop)
  simp only [zero_mul,add_zero] at t
  exact t.congr' (Eventually.of_forall fun m => by ring)

theorem signal_upper (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℝ, r ≤ (m:ℝ)^2 - expansion m + C*scale m →
      r < (m:ℝ)^2 ∧ signal m r ≤ C+δ := by
  have h₀ := (small_second C).eventually
    (gt_mem_nhds (show (0:ℝ) < min (δ/2) 1 by positivity))
  filter_upwards [large_eventually,T_atTop.eventually_ge_atTop 4,h₀] with m hm ht hs
  intro r hr
  have hp := hm.t_pos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm.positive
  let w := V m+C
  have hw : w^2 ≤ min (δ/2) 1*T m := ((div_lt_iff₀ hp).mp hs).le
  have hu : w^2 ≤ T m := hw.trans (mul_le_of_le_one_left hp.le (min_le_right _ _))
  have h₁ : T m/2 ≤ T m - w := by nlinarith [sq_nonneg (w-2)]
  have pos : 0 < T m-w := by linarith
  have h₂ : w^2 / (T m-w) ≤ δ := by
    rw [div_le_iff₀ pos]
    have hv := hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le)
    linarith only [hv,mul_le_mul_of_nonneg_left h₁ hd.le]
  have eq : expansion m-C*scale m = scale m*(T m-w) := by
    unfold expansion scale w
    field_simp
    ring
  have large : scale m*(T m-w) ≤ (m:ℝ)^2-r := by rw [←eq]; linarith
  have pl : 0 < scale m * (T m-w) := by unfold scale; positivity
  have val : (m:ℝ)^2 / (scale m*(T m-w)) = T m+w+w^2/(T m-w) := by
    unfold scale
    field_simp
    ring
  have hi := div_le_div_of_nonneg_left (sq_nonneg (m:ℝ)) pl large
  refine ⟨sub_pos.mp (pl.trans_le large),?_⟩
  unfold signal
  rw [val] at hi
  unfold w at hi h₂
  linarith only [hi,h₂]

end
end MultiplicationBudget.ReverseBounds
