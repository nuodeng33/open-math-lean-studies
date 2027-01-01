module

public import LogRank.RillRunReady

/-! The discrete exponents give constants arbitrarily close to the square root of eight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Real
variable {n : ℕ} {c : ℝ}

theorem coefficient (hn : 8 ≤ n) :
    (output n:ℝ) / √(2*(input n:ℝ)) = √8 * (((n:ℝ)+4)/((n:ℝ)-1))^2 := by
  have hn' : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ)-1 := by linarith only [hn']
  unfold input output
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,
    Nat.cast_sub (by omega)]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  have he : √(2 * (256 * ((n:ℝ) - 1)^4)) = 8*√8*((n:ℝ)-1)^2 := by
    calc
      _ = √((8*√8*((n:ℝ)-1)^2)^2) := by
        congr 1
        rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
        ring
      _ = _ := Real.sqrt_sq (by positivity)
  rw [he,div_pow,← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -8*((n:ℝ)+4)^2*((n:ℝ)-1)^2 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8))

open Filter Topology

theorem coefficient_tendsto :
    Tendsto (fun n : ℕ => (output n:ℝ) / √(2*(input n:ℝ))) atTop (𝓝 (√8)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)-1) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (b+1))] with n hn
    exact le_sub_iff_add_le.mpr hn
  have h : Tendsto (fun n : ℕ => √8 * (1+5/((n:ℝ)-1))^2) atTop (𝓝 (√8)) := by
    simpa only [add_zero,one_pow,mul_one] using
      ((tendsto_const_nhds (x := √8)).mul
        (((tendsto_const_nhds (x := (1:ℝ))).add (ht.const_div_atTop 5)).pow 2))
  apply h.congr'
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hn' : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ)-1 := by linarith only [hn']
  rw [coefficient hn]
  have he : (1:ℝ)+5/((n:ℝ)-1) = ((n:ℝ)+4)/((n:ℝ)-1) := by
    field_simp
    ring
  rw [he]

theorem coefficient_lt (hc : √8 < c) :
    ∃ n : ℕ, 8 ≤ n ∧ (output n:ℝ) / √(2*(input n:ℝ)) < c :=
  ((eventually_ge_atTop 8).and (coefficient_tendsto.eventually (gt_mem_nhds hc))).exists

end LogRank.RillRun
