module

public import SignBudget.Search
public import SignBudget.Witness
public import SignBudget.Capacity
public import SignBudget.Small
public import SignBudget.Asymmetric
public import SignBudget.GrowthThreshold

@[expose] public section

/-!
# Main results for MF-01

The gap-specific formula is MF01.oneRoot. The normalized exponent and
the two polynomials of MF01.positiveScale are fixed before the gap is
known. The endpoint and growth statements use the same unrestricted
straight-line program model.
-/

set_option autoImplicit false
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

theorem Certificate.Data.Valid.order_eq {m : ℕ} {R : ℝ} {d : Certificate.Data}
    (a : d.Valid m R) : Certificate.exponent d.v d.w = Endpoint.order m := by
  let q := Certificate.exponent d.v d.w
  let b := (d.b d.J:ℝ)
  have hb : 0 < b := (a.tests _ le_rfl).1
  let f := fun t : ℝ => b*Real.exp (-t)^q / Endpoint.err m t
  have he : ∀ᶠ t : ℝ in atTop, f t ∈ Icc (R^2)⁻¹ (R^2) := by
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
      (Bell.node_pos a.mesh_gt d.J)] with t ht
    exact a.tail _ (Real.exp_pos _) ht.le
  have hp := zero_lt_one.trans a.slack
  have h₀ : Tendsto (fun t => Real.log (f t)/t) atTop (𝓝 0) := by
    have ht := tendsto_id (x := atTop (α := ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (ht.const_div_atTop (Real.log (R^2)⁻¹)) (ht.const_div_atTop (Real.log (R^2)))
    · filter_upwards [he,eventually_gt_atTop (0:ℝ)] with t hh ht
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hh.1) ht.le
    · filter_upwards [he,eventually_gt_atTop (0:ℝ)] with t hh ht
      exact div_le_div_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le (by positivity) hh.1)
        hh.2) ht.le
  have h₁ : Tendsto (fun t => Real.log (f t)/t) atTop (𝓝 (Endpoint.order m - q)) := by
    have hh := ((Endpoint.order_limit m).add
      ((tendsto_id (x := atTop (α := ℝ))).const_div_atTop (Real.log b))).sub_const q
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    unfold f
    rw [id_eq,Real.log_div (by positivity) (Endpoint.err_pos _ ht).ne',
      Real.log_mul hb.ne' (by positivity),Real.log_rpow (Real.exp_pos _) _,Real.log_exp]
    field_simp
    ring
  exact (sub_eq_zero.mp (tendsto_nhds_unique h₁ h₀)).symm

namespace MF01

open Endpoint Rate

/-- All coefficients are positive rationals. The endpoint power is
the same for any accepted table for this budget. -/
theorem positive_formula (m : ℕ) (δ : ℝ) :
    positiveScale m δ = (1-δ)^order m *
      (aeval (1-δ) (table m).P / aeval (1-δ) (table m).Q) := by
  rw [positiveScale,Certificate.Data.formula,(table_valid m).order_eq]

theorem endpoint (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun h : ℝ => optimal m (1-h) / h ^ (orderQ m : ℝ)) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨c,hc,h⟩ := leading m
  refine ⟨c,hc,h.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
  rw [optimal_eq _ (sub_pos.mpr hx.2) (sub_lt_self _ hx.1)]
  rfl

theorem small_orders :
    order 0 = 1 ∧ order 1 = 1 ∧ order 2 = 2 ∧ order 3 = 4 ∧ order 4 = 7 := by
  have h₀ := Endpoint.bounds 0
  have h₁ := Endpoint.order_succ 0
  have h₂ := Endpoint.order_succ 1
  have h₃ := Endpoint.order_succ 2
  have h₄ := le_order (m := 2) (n := 2) (by norm_num : (0:ℝ)<2)
    (fun _ hd h₁ => Small.upper_two hd.le h₁.le)
  have h₅ := le_order (m := 3) (n := 4) (by norm_num : (0:ℝ)<10)
    (fun _ hd h₁ => Small.upper_three hd.le h₁.le)
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  exact ⟨le_antisymm h₀.2 h₀.1,le_antisymm h₁ (Endpoint.bounds 1).1,
    le_antisymm h₂ h₄,le_antisymm h₃ h₅,order_four⟩

theorem order_eight : 60 ≤ order 8 := by
  obtain ⟨c,hc,h⟩ := Asymmetric.upper
  simpa using le_order (m := 8) (n := 60) hc (fun _ hd h₁ => h _ hd.le h₁.le)

def growth := Rate.endpointRate order

theorem growth_bounds : (60:ℝ)^((8:ℝ)⁻¹) ≤ growth ∧ growth ≤ 2 := by
  refine ⟨?_,(endpointRate_bounds order squeeze_limit).2⟩
  have h := root_le_endpointRate order squeeze_limit (show 0 < 8 by decide)
  push_cast at h
  exact (Real.rpow_le_rpow (by norm_num) order_eight (by positivity : 0 ≤ (8:ℝ)⁻¹)).trans h

theorem growth_limit :
    Tendsto (fun m : ℕ => order m ^ ((m:ℝ)⁻¹)) atTop (𝓝 growth) :=
  endpointRate_tendsto order squeeze_limit

theorem worst_growth {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ => (amplification m t)^((m:ℝ)⁻¹)) atTop (𝓝 growth) :=
  amplification_tendsto order squeeze_limit ht

theorem fixed_growth {δ : ℝ} (hd : 0 < δ) (h₁ : δ < 1) :
    let R := fun m : ℕ => (-Real.log (optimal m δ)) ^ ((m:ℝ)⁻¹)
    growth ≤ liminf R atTop ∧ liminf R atTop ≤ limsup R atTop ∧ limsup R atTop ≤ 2 := by
  simp only [optimal_eq _ hd h₁]
  exact fixed_gap order squeeze_limit hd h₁

end MF01
end SignBudget
