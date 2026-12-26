module

public import RankCompetition.NR01.RefinedScale
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
The asymptotic base-two coefficient, with the real logarithm and
the minimum over all indexed refined coverings.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

open Real Filter
open scoped Topology

def bitsNeeded (n : ℕ) : ℝ := logb 2 n

theorem grows : Tendsto bitsNeeded atTop atTop :=
  (Real.tendsto_logb_atTop (show (1:ℝ) < 2 by norm_num)).comp tendsto_natCast_atTop_atTop

theorem ceil_bits (i : ℕ) : ⌈bitsNeeded i⌉₊ = Nat.clog 2 i := by
  simpa [bitsNeeded] using Real.natCeil_logb_natCast 2 i

theorem ratio_ceil :
    Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ) / bitsNeeded n) atTop (𝓝 1) := by
  simpa only [Function.comp_def,ceil_bits] using tendsto_nat_ceil_div_atTop.comp grows

theorem ratio_small :
    Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ) / n) atTop (𝓝 0) := by
  have hw : Tendsto (fun n : ℕ => bitsNeeded n / n) atTop (𝓝 0) :=
    (Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hv := ratio_ceil.mul hw
  rw [mul_zero] at hv
  apply hv.congr'
  filter_upwards [grows.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  exact div_mul_div_cancel₀ hn.ne'

theorem second_order :
    Tendsto (fun n : ℕ => (Nat.clog 2 (Nat.clog 2 n+1) : ℝ) / bitsNeeded n)
      atTop (𝓝 0) := by
  let k (n : ℕ) := Nat.clog 2 n+1
  have hk : Tendsto k atTop atTop := by
    have ht : Tendsto (Nat.clog 2) atTop atTop := by
      simpa only [Function.comp_def,ceil_bits] using tendsto_nat_ceil_atTop.comp grows
    exact (tendsto_add_atTop_nat 1).comp ht
  have hv : Tendsto (fun i => (k i : ℝ) / bitsNeeded i) atTop (𝓝 1) := by
    simpa only [k,Nat.cast_add,Nat.cast_one,add_div,add_zero] using
      ratio_ceil.add (grows.const_div_atTop 1)
  have hw := (ratio_small.comp hk).mul hv
  rw [zero_mul] at hw
  apply hw.congr'
  exact Eventually.of_forall fun i =>
    div_mul_div_cancel₀ (show (k i:ℝ) ≠ 0 by unfold k;positivity)

theorem ratio_one :
    Tendsto (fun n : ℕ => (rrcb (slack n) : ℝ) / logb 2 n) atTop (𝓝 1) := by
  have ht := (ratio_ceil.add (second_order.const_mul 10)).add (grows.const_div_atTop 20)
  rw [mul_zero,add_zero,add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ratio_ceil ht
  · filter_upwards [eventually_ge_atTop 3,grows.eventually (eventually_gt_atTop (0:ℝ))]
      with n hn hp
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (lower hn)) hp.le
  filter_upwards [eventually_ge_atTop 3,grows.eventually (eventually_gt_atTop (0:ℝ))]
    with n hn hp
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (sharp_scale hn).2
  push_cast at hu
  simpa only [add_div,mul_div_assoc,bitsNeeded] using div_le_div_of_nonneg_right hu hp.le

end RankCompetition.NR01.Refined
