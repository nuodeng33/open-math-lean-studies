module

public import StructureCompetition.TranslatedMatrices.Interpretation

/-! Recovering the sharper loss from a lower bound on all pivot degrees. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {d r : ℕ} {κ : ℝ} {A : Mat n}

lemma extra_match (W : Space n) (u : Vec n) (hr : ∀ i : Index W, r ≤ i.val.val) :
    ∃ x : ℝ → Vec n, Lift (finrank ℝ W-1) x ∧
      ∀ᶠ t in atTop, Perp W ((t^r)⁻¹ • x t - u) := by
  let b := fun (t : ℝ) (i : Index W) => (t^i.val.val)⁻¹*t^r * (u ⬝ᵥ column i)
  let a := fun i : Index W => (0:ℝ)^(i.val.val-r) * (u ⬝ᵥ column i)
  have hh : Tendsto b atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ht := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (i.val.val-r)).mul_const (u ⬝ᵥ column i)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
    unfold b
    rw [ratio_power ht' (hr i)]
  obtain ⟨p,_,hp,h⟩ := right_inverse hh
  refine ⟨_,hp,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t ht ht'
  apply perp_iff.mpr
  intro i
  rw [sub_dotProduct,sub_eq_zero,smul_dotProduct,smul_eq_mul,inv_mul_eq_div,
    div_eq_iff (pow_ne_zero _ ht'.ne'),mul_comm _ (t^r)]
  have he := ht i
  unfold normalized b at he
  rw [mul_assoc] at he
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ht'.ne')) he

lemma divided_error {t : ℝ} (ht : 0 < t) (d r : ℕ) (κ : ℝ) :
    t ^ (-(κ+2*r-2*d)) = ((t^r)⁻¹)^2 * (t^d)^2 / t^κ := by
  rw [error_factor ht,Real.rpow_add ht,mul_comm (2:ℝ) (r:ℝ),
    Real.rpow_natCast_mul ht.le,Real.rpow_two,inv_pow]
  field_simp

theorem lower_adjusted (hl : Lower A κ) (hk : 2*(d:ℝ) < κ+2*r)
    {x : ℝ → Vec n} (hx : Lift d x) :
    ∃ b : ℝ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ᶠ t in atTop, b t ≤ quad A ((t^r)⁻¹ • x t) := by
  obtain ⟨C,_,hC⟩ := hl
  obtain ⟨v,b,hv,he⟩ := hx
  have hc : Continuous (fun u : Vec n => u ⬝ᵥ u) := continuous_id.dotProduct continuous_id
  have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hk)).const_mul C).neg.mul
    (hc.continuousAt.tendsto.comp hv)
  rw [mul_zero,neg_zero,zero_mul] at h
  refine ⟨_,h,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hC,he] with t ht hh hx'
  rw [hx',quad_scale,quad_scale,quad,← pair_shift]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hh (v t)) (sq_nonneg (t^d))) (sq_nonneg ((t^r)⁻¹)))
  simp only [Function.comp_apply,divided_error ht]
  ring

theorem positive_refined (hs : A.IsSymm) (hl : Lower A κ)
    (hr : ∀ i : Index (support A), r ≤ i.val.val)
    (hk : 2*((A.rank-1:ℕ):ℝ) < κ+2*r) : A.PosSemidef := by
  rw [psd_iff hs]
  intro u
  obtain ⟨x,hx,he⟩ := extra_match (support A) u hr
  rw [support_rank] at hx
  obtain ⟨b,hb,ht⟩ := lower_adjusted hl hk hx
  refine le_of_tendsto hb ?_
  filter_upwards [ht,he] with t ht' he'
  exact ht'.trans_eq (quad_replace hs he')

end

end StructureCompetition.TranslatedMatrices
