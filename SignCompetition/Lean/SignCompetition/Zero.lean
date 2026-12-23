module

public import SignCompetition.Circuit
public import SignBudget.Squeeze

/-!
At budget zero the fixed graph has two free real weights. Continuous
retuning attains the exact error at every gap. Freezing both weights
instead costs an additive 1/8 above the pointwise error curve.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Polynomial SignBudget SignBudget.Pencil SignBudget.Pencil.Compiler

namespace SignCompetition.Zero

def pair (b a : ℝ) : Params 0 := ![b, a]

theorem pair_eval (b a x : ℝ) : (program 0 (pair b a)).eval x = b + a*x := by
  norm_num [program, readout, line, Finset.sum_range_succ, Compiler.weights, row,
    slots, wire, width, pair]
  rfl

private theorem exists_pair (z : Params 0) : ∃ b a : ℝ, z = pair b a := by
  change Fin 2 → ℝ at z
  refine ⟨z 0, z 1, ?_⟩
  change z = ![z 0, z 1]
  funext i
  fin_cases i <;> rfl

theorem error {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) : E 0 δ = (1-δ)/(1+δ) := by
  exact le_antisymm (Rate.linear_upper 0 hd h1) (by simpa using degree_lower 0 hd h1)

/-- One continuous choice of weights attains all the pointwise infima. -/
theorem continuous_optimal :
    ContinuousOn (fun δ : ℝ => pair 0 (2/(1+δ))) (Ioo 0 1) ∧
    ∀ δ ∈ Ioo (0:ℝ) 1, Fits (program 0 (pair 0 (2/(1+δ)))) δ (E 0 δ) := by
  constructor
  · apply continuousOn_pi.mpr
    intro i
    change Fin 2 at i
    fin_cases i
    · exact continuousOn_const
    · change ContinuousOn (fun δ : ℝ => 2/(1+δ)) (Ioo 0 1)
      exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun δ hδ => ne_of_gt (add_pos zero_lt_one hδ.1))
  · rintro δ ⟨hd, h1⟩
    rw [error hd h1]
    have hp : 0 < 1+δ := by positivity
    refine ⟨div_nonneg (sub_nonneg.mpr h1.le) hp.le, ?_⟩
    rintro x ⟨hx, hx'⟩
    simp only [pair_eval, zero_add, abs_le]
    constructor <;> constructor <;> field_simp <;> linarith

theorem fixed_upper {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    Fits (program 0 (pair 0 (9/8))) δ (E 0 δ + 1/8) := by
  rw [error hd h1]
  have hn : 0 ≤ (1-δ)/(1+δ) := div_nonneg (sub_nonneg.mpr h1.le) (by positivity)
  have hlo : 1 - 9/8 * δ ≤ (1-δ)/(1+δ) + 1/8 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (1-3*δ)]
  refine ⟨by positivity, ?_⟩
  rintro x ⟨hx, hx'⟩
  simp only [pair_eval, zero_add, abs_le]
  constructor <;> constructor <;> linarith only [hx, hx', hlo, hn]

/-- Combining the two signs removes the unrestricted intercept. -/
private theorem slope_bounds {b a δ ε x : ℝ}
    (hf : Fits (program 0 (pair b a)) δ ε) (hx : x ∈ Icc δ 1) :
    1 - ε ≤ a*x ∧ a*x ≤ 1 + ε := by
  obtain ⟨h, g⟩ := hf.2 x hx
  rw [pair_eval, abs_le] at h g
  constructor <;> linarith

theorem fixed_lower {z : Params 0} {B : ℝ}
    (hf : ∀ δ ∈ Ioo (0:ℝ) 1, Fits (program 0 z) δ (E 0 δ + B)) : 1/8 ≤ B := by
  obtain ⟨b, a, rfl⟩ := exists_pair z
  have hlo := (slope_bounds (hf (1/3) (by norm_num))
    (show (1/3:ℝ) ∈ Icc (1/3) 1 by norm_num)).1
  rw [error (by norm_num : (0:ℝ) < 1/3) (by norm_num)] at hlo
  have hup : a ≤ 1 + B := by
    have hc : ContinuousAt (fun δ : ℝ => 1 + ((1-δ)/(1+δ) + B)) 1 := by
      fun_prop (disch := norm_num)
    have ht : Tendsto (fun δ : ℝ => 1 + ((1-δ)/(1+δ) + B)) (𝓝[<] 1) (𝓝 (1+B)) := by
      simpa using (hc.continuousWithinAt (s := Iio 1)).tendsto
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with δ hδ
    have h := (slope_bounds (hf δ hδ) (show (1:ℝ) ∈ Icc δ 1 from ⟨hδ.2.le, le_rfl⟩)).2
    rwa [mul_one, error hδ.1 hδ.2] at h
  linarith only [hlo, hup]

/-- Least uniform additive excess over the gap-dependent optimum when both
weights are fixed before learning the gap. -/
theorem fixed_excess :
    IsLeast {B : ℝ | ∃ z : Params 0, ∀ δ ∈ Ioo (0:ℝ) 1,
      Fits (program 0 z) δ (E 0 δ + B)} (1/8) := by
  refine ⟨⟨pair 0 (9/8), fun _ hδ => fixed_upper hδ.1 hδ.2⟩, ?_⟩
  rintro B ⟨z, hz⟩
  exact fixed_lower hz

end SignCompetition.Zero
