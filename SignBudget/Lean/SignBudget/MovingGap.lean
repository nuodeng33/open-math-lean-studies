module

public import SignBudget.EndpointRate

@[expose] public section

/-!
# Moving gaps and the accumulation rates

Suppose t = log ((1+δ)/(1-δ)) stays positive and log t = o(m).
The lower and upper double exponential rates are the same as at
any fixed gap. The existence of a common pointwise limit is not
assumed or implied. The argument needs no endpoint order hypotheses.
-/

set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Rate

variable {t δ : ℝ}

private theorem cubic_sq (hd : 0 < δ) (h1 : δ < 1) :
    E 2 δ ^ 2 ≤ ((1-δ)/(1+δ))^3 := by
  let q : Poly := C (1/2) * (X * (C 3 - X * X))
  have hq : Feasible 2 q := by
    have h := Built.start.gate Built.start.x_mem Built.start.x_mem
    have h' := h.gate h.x_mem (Submodule.sub_mem _ (h.const_mem 3) (made _ _ _))
    exact ⟨_,h',scale (1/2) (made _ _ _)⟩
  let b := δ*(3-δ*δ)/2
  have hb : 0 < b := div_pos (mul_pos hd (by nlinarith)) (by norm_num)
  have hb' : b < 1 := by
    have hh := mul_pos (sq_pos_of_ne_zero (sub_pos.mpr h1).ne')
      (show 0 < 2 + δ by linarith)
    unfold b
    linarith
  have hm : Moves q δ b := by
    intro x hx
    obtain ⟨hx,hx'⟩ := hx
    have ha : 0 ≤ (x-δ)*(3-x*x-δ*x-δ*δ) := mul_nonneg (by linarith)
      (by nlinarith [mul_nonneg (show 0 ≤ 1-δ by linarith) (show 0 ≤ x by linarith)])
    have hu : 0 ≤ (1-x)^2*(2+x) := mul_nonneg (sq_nonneg _) (by linarith)
    simp only [q,eval_mul,eval_C,eval_X,eval_sub,mem_Icc,b]
    constructor <;> constructor <;> linarith
  have he : E 2 δ ≤ E 0 b := by
    apply le_E
    exact fun p hp ε hε => E_le (hq.comp hp) (hε.after hm)
  have hp : 0 ≤ E 2 δ :=
    le_trans (by apply pow_nonneg; exact div_nonneg (by linarith) (by positivity))
      (degree_lower 2 hd h1)
  apply (pow_le_pow_left₀ hp (he.trans (linear_upper 0 hb hb')) 2).trans
  have h₀ := sub_pos.mpr h1
  have h₂ : 0 < 2-δ := by linarith
  have h₃ : (1-b)/(1+b) = ((1-δ)/(1+δ))^2*((2+δ)/(2-δ)) := by
    rw [div_eq_iff (by positivity : (1:ℝ)+b ≠ 0)]
    unfold b
    field_simp
    ring
  have hr : (1-δ)/(1+δ)*((2+δ)/(2-δ))^2 ≤ 1 := by
    field_simp
    linarith [show 0 ≤ δ^3 by positivity]
  rw [h₃]
  calc
    _ = ((1-δ)/(1+δ))^3 * ((1-δ)/(1+δ)*((2+δ)/(2-δ))^2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hr

/-- The two-product block multiplies logarithmic precision by at least 3/2
on the entire half-line, even for arbitrarily small input gaps. -/
theorem squeeze_cubic (ht : 0 < t) : (3/2 : ℝ)*t ≤ squeeze 2 t := by
  have h := cubic_sq (gapAt_pos ht) (gapAt_lt_one t)
  rw [gapAt_ratio] at h
  have h' := Real.log_le_log (pow_pos (squeeze_E_pos 2 ht) 2) h
  rw [Real.log_pow,Real.log_pow,Real.log_exp] at h'
  push_cast at h'
  unfold squeeze
  linarith

theorem squeeze_geometric (n : ℕ) (ht : 0 < t) :
    (3/2:ℝ)^n * t ≤ squeeze (2*n) t := by
  induction n with
  | zero => simpa using (squeeze_bounds 0 ht).1
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ)≤3/2)).trans
      ((squeeze_cubic (squeeze_pos _ ht)).trans (squeeze_comp _ _ ht))

theorem squeeze_log_gain (m : ℕ) (ht : 0 < t) :
    ((m:ℝ)-1) * (Real.log (3/2)/2) + Real.log t ≤ Real.log (squeeze m t) := by
  have h := (squeeze_geometric (m/2) ht).trans (squeeze_mono_budget (Nat.mul_div_le m 2) ht)
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) ht.ne',Real.log_pow] at h'
  have hb : (m:ℝ) ≤ 2*↑(m/2 : ℕ)+1 := by
    exact_mod_cast (show m ≤ 2*(m/2)+1 by omega)
  have hc := Real.log_pos (by norm_num : (1:ℝ)<3/2)
  linarith [mul_le_mul_of_nonneg_right hb hc.le]

/-- Absolute values of t may move in either direction, subexponentially
in the budget. No monotonicity of the moving gap is required. -/
def Mild (u : ℕ → ℝ) : Prop :=
  (∀ m, 0 < u m) ∧ Tendsto (fun m : ℕ => Real.log (u m) / m) atTop (𝓝 0)

theorem mild_const (ht : 0 < t) : Mild (fun _ => t) :=
  ⟨fun _ => ht,tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop⟩

def logRate (u : ℕ → ℝ) (m : ℕ) := Real.log (squeeze m (u m)) / (m:ℝ)

variable {u v : ℕ → ℝ}

theorem Mild.above (h : Mild u) : IsBoundedUnder (· ≤ ·) atTop (logRate u) := by
  apply (h.2.const_add (Real.log 2)).isBoundedUnder_le.mono_le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h' := Real.log_le_log (squeeze_pos m (h.1 m)) (squeeze_bounds m (h.1 m)).2
  rw [Real.log_mul (by positivity) (h.1 m).ne',Real.log_pow] at h'
  unfold logRate
  field_simp
  linarith

theorem Mild.below (h : Mild u) : IsBoundedUnder (· ≥ ·) atTop (logRate u) := by
  apply h.2.isBoundedUnder_ge.mono_ge
  exact Eventually.of_forall fun m => div_le_div_of_nonneg_right
    (Real.log_le_log (h.1 m) (squeeze_bounds m (h.1 m)).1) (by positivity)


private theorem off_center {a : ℕ → ℕ} {A : ℝ} (hu : Mild u)
    (ha : Tendsto a atTop atTop)
    (hA : Tendsto (fun m : ℕ => (a m:ℝ)/m) atTop (𝓝 A)) :
    Tendsto (fun m : ℕ => Real.log (u (a m))/m) atTop (𝓝 0) := by
  have h := (hu.2.comp ha).mul hA
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop (0:ℕ))] with m hm
  have hpos : 0 < (a m:ℝ) := by exact_mod_cast hm
  dsimp
  field_simp

/-- A strict increase in the linear scale of the budget absorbs the
difference between any two mild input gaps. -/
theorem compare_linear (hu : Mild u) (hv : Mild v)
    {a b : ℕ → ℕ} {A B : ℝ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hA : Tendsto (fun m : ℕ => (a m:ℝ)/m) atTop (𝓝 A))
    (hB : Tendsto (fun m : ℕ => (b m:ℝ)/m) atTop (𝓝 B)) (hAB : A < B) :
    ∀ᶠ m : ℕ in atTop, squeeze (a m) (u (a m)) ≤ squeeze (b m) (v (b m)) := by
  have h₁ := off_center hu ha hA
  have h₂ := off_center hv hb hB
  let c := Real.log (3/2) / 2
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have h₃ : Tendsto (fun m : ℕ => (1:ℝ)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₄ := (((hB.sub hA).sub h₃).mul_const c).add h₂
  have h₅ := h₁.eventually_lt h₄ (by rw [sub_zero,add_zero]; exact mul_pos (sub_pos.mpr hAB) hc)
  filter_upwards [eventually_gt_atTop (0:ℕ),hA.eventually_lt hB hAB,h₅] with m hm hab he
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlt : a m < b m := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hm').mp hab
  have hlog : Real.log (u (a m)) ≤ Real.log (squeeze (b m-a m) (v (b m))) := by
    apply le_trans _ (squeeze_log_gain (b m-a m) (hv.1 _))
    rw [Nat.cast_sub hlt.le]
    change _ ≤ ((b m : ℝ)-(a m : ℝ)-1)*c + _
    field_simp at he
    linarith
  have h := (Real.log_le_log_iff (hu.1 _) (squeeze_pos _ (hv.1 _))).mp hlog
  have hl := (squeeze_mono (a m) (hu.1 _) h).trans (squeeze_comp (b m-a m) (a m) (hv.1 _))
  rwa [Nat.sub_add_cancel hlt.le] at hl

private theorem ratio_id : Tendsto (fun m : ℕ => (id m:ℝ)/m) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  simp [hm.ne']

private def dilation (r : ℝ) (m : ℕ) : ℕ := ⌊r*(m:ℝ)⌋₊

private theorem dilation_lim {r : ℝ} (hr : 0 < r) :
    Tendsto (dilation r) atTop atTop ∧
      Tendsto (fun m : ℕ => (dilation r m:ℝ)/m) atTop (𝓝 r) :=
  ⟨tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr),
   (tendsto_nat_floor_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop⟩

private theorem shifted {r : ℝ} {m : ℕ} (hn : 0 < dilation r m) :
    Real.log (squeeze (dilation r m) (u (dilation r m))) / (m:ℝ) =
      logRate u (dilation r m) * ((dilation r m:ℝ)/m) := by
  unfold logRate
  have hpos : 0 < (dilation r m:ℝ) := by exact_mod_cast hn
  field_simp


theorem Mild.limsup_le (hu : Mild u) (hv : Mild v) :
    limsup (logRate u) atTop ≤ limsup (logRate v) atTop := by
  apply (limsup_le_iff hu.below.isCoboundedUnder_le hu.above).mpr
  intro x hx
  obtain ⟨y,hy,hyx⟩ := exists_between hx
  have he : ∀ᶠ r : ℝ in 𝓝[>] (1:ℝ), y*r < x :=
    ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℝ))).const_mul y).eventually_lt_const
      (by simpa using hyx)
  obtain ⟨r,hr,hr'⟩ := (eventually_mem_nhdsWithin.and he).exists
  have hr₁ : 1 < r := hr
  obtain ⟨ha,hA⟩ := dilation_lim (zero_lt_one.trans hr₁)
  have hb := (limsup_le_iff hv.below.isCoboundedUnder_le hv.above).mp le_rfl y hy
  have hcomp := compare_linear hu hv tendsto_id ha ratio_id hA hr₁
  filter_upwards [hcomp, ha.eventually hb, ha.eventually (eventually_gt_atTop (0:ℕ)),
    (hA.const_mul y).eventually_lt_const hr'] with m hcmp hb' hn hlast
  calc
    logRate u m ≤ Real.log (squeeze (dilation r m) (v (dilation r m))) / (m:ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (squeeze_pos _ (hu.1 _)) hcmp) (by positivity)
    _ = logRate v (dilation r m) * ((dilation r m:ℝ)/m) := shifted hn
    _ ≤ y * ((dilation r m:ℝ)/m) := mul_le_mul_of_nonneg_right hb'.le (by positivity)
    _ < x := hlast

theorem Mild.liminf_le (hu : Mild u) (hv : Mild v) :
    liminf (logRate u) atTop ≤ liminf (logRate v) atTop := by
  apply (le_liminf_iff hv.above.isCoboundedUnder_ge hv.below).mpr
  intro x hx
  obtain ⟨y,hxy,hy⟩ := exists_between hx
  have he : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), x < y*r :=
    ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℝ))).const_mul y).eventually_const_lt
      (by simpa using hxy)
  have hp : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), 0 < r :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hr₀,hr'⟩ := (eventually_mem_nhdsWithin.and (hp.and he)).exists
  have hr₁ : r < 1 := hr
  obtain ⟨ha,hA⟩ := dilation_lim hr₀
  have hb := (le_liminf_iff hu.above.isCoboundedUnder_ge hu.below).mp le_rfl y hy
  have hcomp := compare_linear hu hv ha tendsto_id hA ratio_id hr₁
  filter_upwards [hcomp, ha.eventually hb, ha.eventually (eventually_gt_atTop (0:ℕ)),
    (hA.const_mul y).eventually_const_lt hr'] with m hcmp hb' hn hlast
  calc
    x < y * ((dilation r m:ℝ)/m) := hlast
    _ ≤ logRate u (dilation r m) * ((dilation r m:ℝ)/m) :=
      mul_le_mul_of_nonneg_right hb'.le (by positivity)
    _ = Real.log (squeeze (dilation r m) (u (dilation r m))) / (m:ℝ) := (shifted hn).symm
    _ ≤ logRate v m :=
      div_le_div_of_nonneg_right (Real.log_le_log (squeeze_pos _ (hu.1 _)) hcmp) (by positivity)


private theorem Mild.pointRate_eq (hu : Mild u) :
    (fun m => pointRate (u m) m) = Real.exp ∘ logRate u := by
  funext m
  simp only [Function.comp_apply,logRate,pointRate,Real.rpow_def_of_pos
    (squeeze_pos m (hu.1 m)),div_eq_mul_inv]

/-- Both exponential accumulation rates are invariant under any mild change
in the input logarithmic gap. -/
theorem moving_rates (hu : Mild u) (hv : Mild v) :
    liminf (fun m => pointRate (u m) m) atTop = liminf (fun m => pointRate (v m) m) atTop ∧
    limsup (fun m => pointRate (u m) m) atTop = limsup (fun m => pointRate (v m) m) atTop := by
  rw [hu.pointRate_eq,hv.pointRate_eq]
  constructor
  · rw [←Real.exp_monotone.map_liminf_of_continuousAt _
        Real.continuous_exp.continuousAt hu.above.isCoboundedUnder_ge hu.below,
      ←Real.exp_monotone.map_liminf_of_continuousAt _
        Real.continuous_exp.continuousAt hv.above.isCoboundedUnder_ge hv.below]
    exact congrArg Real.exp (le_antisymm (hu.liminf_le hv) (hv.liminf_le hu))
  · rw [←Real.exp_monotone.map_limsup_of_continuousAt _
        Real.continuous_exp.continuousAt hu.above hu.below.isCoboundedUnder_le,
      ←Real.exp_monotone.map_limsup_of_continuousAt _
        Real.continuous_exp.continuousAt hv.above hv.below.isCoboundedUnder_le]
    exact congrArg Real.exp (le_antisymm (hu.limsup_le hv) (hv.limsup_le hu))

def inputLog (δ : ℝ) := Real.log ((1+δ)/(1-δ))

theorem inputLog_pos (hd : 0 < δ) (h1 : δ < 1) : 0 < inputLog δ :=
  Real.log_pos ((one_lt_div (sub_pos.mpr h1)).mpr (by linarith))

def errorBase (m : ℕ) (δ : ℝ) := (-Real.log (E m δ)) ^ ((m:ℝ)⁻¹)

theorem pointRate_inputLog (m : ℕ) (hd : 0 < δ) (h1 : δ < 1) :
    pointRate (inputLog δ) m = errorBase m δ := by
  rw [pointRate,squeeze,inputLog,gapAt_of_gap hd h1,errorBase]

/-- In the original interval variable, the gap may move with m, provided
log log ((1+δ)/(1-δ)) = o(m). The two rates equal their counterparts at
any constant gap in (0,1). -/
theorem moving_gap {D : ℕ → ℝ} (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1)
    (h : Tendsto (fun m : ℕ => Real.log (inputLog (D m)) / m) atTop (𝓝 0))
    (hd : 0 < δ) (h1 : δ < 1) :
    liminf (fun m => errorBase m (D m)) atTop = liminf (fun m => errorBase m δ) atTop ∧
    limsup (fun m => errorBase m (D m)) atTop = limsup (fun m => errorBase m δ) atTop := by
  have hh : Mild (fun m => inputLog (D m)) :=
    ⟨fun m => inputLog_pos (hD m).1 (hD m).2,h⟩
  have h' := moving_rates hh (mild_const (inputLog_pos hd h1))
  simp only [fun m => pointRate_inputLog m (hD m).1 (hD m).2,
    fun m => pointRate_inputLog m hd h1] at h'
  exact h'

/-- No assumption about endpoint exponents is needed for fixed gaps. -/
theorem fixed_gap_invariance {σ : ℝ} (hs : 0 < σ) (hs' : σ < 1)
    (hd : 0 < δ) (h1 : δ < 1) :
    liminf (fun m => errorBase m σ) atTop = liminf (fun m => errorBase m δ) atTop ∧
    limsup (fun m => errorBase m σ) atTop = limsup (fun m => errorBase m δ) atTop :=
  moving_gap (D := fun _ => σ) (fun _ => ⟨hs,hs'⟩)
    (mild_const (inputLog_pos hs hs')).2 hd h1

end SignBudget.Rate
