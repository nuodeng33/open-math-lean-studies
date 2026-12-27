module

public import RA18.SparseShearRates
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A sign test on the first two coefficients of every common price path. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Shear
open Matrix Finset Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A B : Matrix ι (Fin r) ℝ} {w v b : ι → ℝ} {h x : Fin r → ℝ} {S : Finset ι}

private theorem zero_first {a : ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), t*a ≤ t^2 * f t) : a = 0 ∧ 0 ≤ f 0 := by
  have hc : ContinuousAt (fun t : ℝ => t * f t) 0 := continuousAt_id.mul hf
  have h₁ : a ≤ 0 * f 0 := by
    refine ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi (0:ℝ))).tendsto ?_
    filter_upwards [small_positive,he.filter_mono nhdsWithin_le_nhds] with t ht hw
    exact le_of_mul_le_mul_left (by simpa only [← mul_assoc,← pow_two] using hw :
      t*a ≤ t*(t * f t)) ht
  have h₂ : 0 * f 0 ≤ a := by
    refine le_of_tendsto (hc.continuousWithinAt (s := Set.Iio (0:ℝ))).tendsto ?_
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with t ht hw
    change t < 0 at ht
    refine le_of_not_gt fun hh => ?_
    have hb : t * (t * f t) < t*a := mul_lt_mul_of_neg_left hh ht
    rw [← mul_assoc,← pow_two] at hb
    exact hb.not_ge hw
  have ha : a = 0 := (le_antisymm h₁ h₂).trans (zero_mul _)
  refine ⟨ha,ge_of_tendsto (hf.continuousWithinAt (s := Set.Ioi (0:ℝ))).tendsto ?_⟩
  filter_upwards [small_positive,he.filter_mono nhdsWithin_le_nhds] with t ht hw
  rw [ha,mul_zero] at hw
  exact nonneg_of_mul_nonneg_right hw (sq_pos_of_pos ht)

private theorem continuous_test
    (L Q : Matrix ι ι ℝ) (R : ι → ℝ) (k : ℝ) (v : ℝ → ι → ℝ) (hv : ContinuousAt v 0) :
    ContinuousAt (fun t : ℝ => ∑ i, ((L *ᵥ (L *ᵥ v t)) i + t * (L *ᵥ (Q *ᵥ v t)) i -
      (Q *ᵥ v t) i - k * R i + t * k * (L *ᵥ R) i)) 0 := by
  have hm (C : Matrix ι ι ℝ) {f : ℝ → ι → ℝ} (he : ContinuousAt f 0) :
      ContinuousAt (fun t => C *ᵥ f t) 0 :=
    (continuous_const.matrix_mulVec continuous_id :
      Continuous fun x : ι → ℝ => C *ᵥ x).continuousAt.comp he
  have h₁ := hm L (hm L hv)
  have h₂ := hm L (hm Q hv)
  have h₃ := hm Q hv
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((((tendsto_pi_nhds.mp h₁.tendsto i).add
    (tendsto_id.mul (tendsto_pi_nhds.mp h₂.tendsto i))).sub
    (tendsto_pi_nhds.mp h₃.tendsto i)).sub tendsto_const_nhds).add
    ((tendsto_id.mul tendsto_const_nhds).mul tendsto_const_nhds)

namespace Coordinates
variable (C : Coordinates A b h) {k : ℝ}

def delta (w : ι → ℝ) (k t : ℝ) :=
  ∑ i, ((C.L *ᵥ (C.L *ᵥ C.rates w k t)) i + t * (C.L *ᵥ (C.Q *ᵥ C.rates w k t)) i -
    (C.Q *ᵥ C.rates w k t) i - k * C.R i + t * k * (C.L *ᵥ C.R) i)

theorem identity (w : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), (∑ i, C.rates w k t i) - ∑ i, w i =
      t^2 * C.delta w k t - t * ∑ i, (C.L *ᵥ w) i := by
  filter_upwards [C.solves (k := k) w] with t ht
  have hh := congrArg C.L.mulVec ht
  simp only [mix,target,add_mulVec,one_mulVec,smul_mulVec,mulVec_add,mulVec_sub,mulVec_smul]
    at ht hh
  rw [delta,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hx := congrFun ht i
  have hy := congrFun hh i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hx hy
  linarith only [hx,congrArg (fun a : ℝ => t * a) hy]

theorem necessary (hp : Split A w b h k) (hm : Minimum A w) :
    (∑ i, (C.L *ᵥ w) i) = 0 ∧
    0 ≤ ∑ i, ((C.L *ᵥ (C.L *ᵥ w)) i - (C.Q *ᵥ w) i - k * C.R i) := by
  have hc : ContinuousAt (C.rates w k) 0 := by
    rw [ContinuousAt,C.initial]
    exact C.limit _
  have hd : ContinuousAt (C.delta w k) 0 := continuous_test C.L C.Q C.R k _ hc
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), t * (∑ i, (C.L *ᵥ w) i) ≤ t^2 * C.delta w k t := by
    filter_upwards [C.identity (k := k) w,C.comparison hp hm] with t ht he
    exact sub_nonneg.mp (ht ▸ sub_nonneg.mpr he.2)
  simpa only [delta,C.initial,zero_mul,add_zero] using zero_first hd hh

end Coordinates

end RA18.Weight.Shear
