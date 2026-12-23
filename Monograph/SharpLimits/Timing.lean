module

public import SharpLimits.Geometric

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

open Filter Topology SecondTerm

def layers (t : ℕ) := Nat.log 2 (t/128)

variable {t h j : ℕ}

lemma initial_depth (h : ℕ) : ∃ j : ℕ, 0 < j ∧ 256*budget h ≤ 2^j :=
  ⟨256*budget h+1,by omega,le_trans (Nat.le_succ _) Nat.lt_two_pow_self.le⟩

lemma layer_bounds (ht : 128 ≤ t) :
    128*2^layers t ≤ t ∧ t < 256*2^layers t := by
  have pos := Nat.div_pos ht (show 0 < 128 by decide)
  have lo := (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mp
    (Nat.pow_log_le_self 2 pos.ne')
  have hi := (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t/128))
  rw [pow_succ] at hi
  unfold layers
  omega

lemma deep_enough (ht : 128 ≤ t) (hj : 256*budget h ≤ 2^j) :
    budget h*t ≤ 2^(j+layers t) := by
  rw [pow_add]
  calc
    _ ≤ budget h*(256*2^layers t) := Nat.mul_le_mul_left _ (layer_bounds ht).2.le
    _ = 256*budget h*2^layers t := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hj

lemma layers_grow : Tendsto layers atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k*128)] with t ht
  exact Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le (by decide)).mpr ht)

lemma cycles_grow (ph : 0 < h) : Tendsto (fun m : ℕ => cycles m h) atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [T_atTop.eventually_ge_atTop ((k:ℝ)*rate h)] with m hm
  have p : 0 < (rate h:ℝ) := by exact_mod_cast rate_pos ph
  exact_mod_cast ((le_div_iff₀ p).mpr hm).trans (Nat.le_ceil _)

lemma cube_credit (D : ℕ) : ∀ᶠ t : ℕ in atTop, D*t^3 ≤ 2^t := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 3
    (by norm_num : (1:ℝ) < 2)).const_mul (D:ℝ)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with t ht
  change (D:ℝ)*((t:ℝ)^3/(2:ℝ)^t) < 1 at ht
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at ht
  exact_mod_cast ht.le

lemma faster (D u v : ℕ) (hu : 0 < u) (hv : u < v) :
    ∀ᶠ q : ℕ in atTop, D*u^q ≤ v^q := by
  have h : (1:ℝ) < (v:ℝ)/u :=
    (one_lt_div (by positivity)).mpr (by exact_mod_cast hv)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt h).eventually_ge_atTop (D:ℝ)] with q hq
  rw [div_pow,le_div_iff₀ (by positivity)] at hq
  exact_mod_cast hq

end
end MultiplicationBudget.SharpLimits
