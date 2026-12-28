module

public import SignBudget.Endpoint

@[expose] public section

set_option autoImplicit false
open Set Filter Topology
noncomputable section
namespace SignBudget.Endpoint

/-- The rational exponent is uniquely determined by the error.
Its finite extraction is described by the polynomial equation and the
slope tests in the accompanying text. -/
def orderQ (m : ℕ) : ℚ := Classical.choose (comparison m m le_rfl)
def order (m : ℕ) : ℝ := orderQ m

theorem order_limit (m : ℕ) :
    Tendsto (fun t => -Real.log (err m t) / t) atTop (𝓝 (order m)) :=
  exponent_unique (loss_pos m) (Classical.choose_spec (comparison m m le_rfl))

theorem common_order {m j : ℕ} (hm : m ≤ j) :
    FitsBetween m (order m) (loss j) := by
  obtain ⟨q,hq⟩ := comparison m j hm
  have h := tendsto_nhds_unique (order_limit m) (exponent_unique (loss_pos _) hq)
  rwa [h]

theorem scaled_limit (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (scaled m (order m)) atTop (𝓝 c) := by
  let v := scaled m (order m)
  have hL : IsBoundedUnder (· ≥ ·) atTop v := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact mul_nonneg (err_pos m ht).le (Real.exp_pos _).le
  have hU : IsBoundedUnder (· ≤ ·) atTop v := by
    obtain ⟨f,c,_,hf,he⟩ := common_order (le_refl m)
    apply hf.isBoundedUnder_le.mono_le
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (he t ht).1
  have bound {j : ℕ} (hm : m ≤ j) :
      0 < liminf v atTop ∧ limsup v atTop ≤ loss j * liminf v atTop := by
    obtain ⟨f,c,hc,hf,he⟩ := common_order hm
    have hl : c / loss j ≤ liminf v atTop := by
      have ha := hf.div_const (loss j)
      rw [← ha.liminf_eq]
      refine liminf_le_liminf ?_ ha.isBoundedUnder_ge hU.isCoboundedUnder_ge
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [div_le_iff₀ (loss_pos j), mul_comm]
      exact (he t ht).2
    have hu : limsup v atTop ≤ c := by
      rw [← hf.limsup_eq]
      refine limsup_le_limsup ?_ hL.isCoboundedUnder_le hf.isBoundedUnder_le
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (he t ht).1
    exact ⟨(div_pos hc (loss_pos _)).trans_le hl,hu.trans
      (by rw [mul_comm]; exact (div_le_iff₀ (loss_pos _)).mp hl)⟩
  refine ⟨_,(bound (le_refl m)).1,tendsto_of_le_liminf_of_limsup_le le_rfl ?_ hU hL⟩
  have h := ge_of_tendsto (loss_tendsto.mul_const (liminf v atTop))
    ((eventually_ge_atTop m).mono fun _ hm => (bound hm).2)
  simpa only [one_mul] using h

/-- A positive leading constant for the optimal uniform error, for
each fixed multiplication budget, without compactness of the weights. -/
theorem leading (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun h : ℝ => E m (1-h) / h ^ order m) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨c,hc,h⟩ := scaled_limit m
  have hl := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ⟨c,hc,(h.comp hl).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  simp only [Function.comp_apply,scaled,err,neg_neg,Real.exp_log hx',Real.rpow_def_of_pos hx']
  rw [div_eq_mul_inv,← Real.exp_neg]
  congr 2
  ring

open Rate

theorem squeeze_limit (m : ℕ) :
    Tendsto (fun t : ℝ => squeeze m t / t) atTop (𝓝 (order m)) := by
  let w := fun t => -Real.log (1-gapAt t)
  have hw (t : ℝ) : w t = t - Real.log (1+gapAt t) := by
    have h : 0 < 1+gapAt t := by
      unfold gapAt
      rw [← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ (by positivity)]
      linarith [Real.exp_pos t]
    have e := congrArg Real.log (gapAt_ratio t)
    rw [Real.log_div (sub_pos.mpr (gapAt_lt_one _)).ne' h.ne',Real.log_exp] at e
    unfold w
    linarith
  have hw₁ : Tendsto (fun t : ℝ => w t / t) atTop (𝓝 1) := by
    have ha : Tendsto (fun t : ℝ => 1-Real.log 2 / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_id (x := atTop (α := ℝ))).const_div_atTop (Real.log 2))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have hp := gapAt_pos ht
      have hl : Real.log (1+gapAt t) ≤ Real.log 2 :=
        Real.log_le_log (by positivity) (by linarith [gapAt_lt_one t])
      rw [hw,sub_div,div_self ht.ne']
      exact sub_le_sub_left (div_le_div_of_nonneg_right hl ht.le) _
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [hw,div_le_one ht]
      exact sub_le_self _ (Real.log_nonneg (by linarith [gapAt_pos ht]))
  have hw₂ : Tendsto w atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (b+Real.log 2)] with t ht hb
    have h : Real.log (1+gapAt t) ≤ Real.log 2 :=
      Real.log_le_log (by linarith [gapAt_pos ht]) (by linarith [gapAt_lt_one t])
    rw [hw]
    linarith
  rw [← mul_one (order m)]
  refine (((order_limit m).comp hw₂).mul hw₁).congr' ?_
  filter_upwards [hw₂.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  have hw₃ : err m (w t) = E m (gapAt t) := by
    rw [err, show w t = -Real.log (1-gapAt t) from rfl,neg_neg,
      Real.exp_log (sub_pos.mpr (gapAt_lt_one t)),sub_sub_cancel]
  simp only [Function.comp_apply,hw₃,squeeze]
  rw [← mul_div_assoc,div_mul_cancel₀ _ ht.ne']

theorem bounds (m : ℕ) : 1 ≤ order m ∧ order m ≤ (2:ℝ)^m :=
  alpha_bounds order squeeze_limit m

theorem supermultiplicative (m n : ℕ) : order m * order n ≤ order (m+n) :=
  alpha_supermul order squeeze_limit m n

end SignBudget.Endpoint
