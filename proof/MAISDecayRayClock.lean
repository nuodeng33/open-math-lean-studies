module

public import MAISDecayCritical
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Scalar critical ray: solve the equation globally by inverting the
separated positive clock in the coordinate y = h⁻². -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set

/-- Softmax-weighted mean sign for balanced logits ±s. -/
def bias (s : ℝ) := (Real.exp s - Real.exp (-s)) / (Real.exp s + Real.exp (-s))

theorem bias_pos {s : ℝ} (hs : 0 < s) : 0 < bias s :=
  div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)

theorem bias_lt_one (s : ℝ) : bias s < 1 := by
  rw [bias, div_lt_iff₀ (by positivity)]
  linarith [Real.exp_pos (-s)]

theorem bias_continuous : Continuous bias := by
  unfold bias
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ => by positivity

private theorem bias_deriv : HasDerivAt bias 1 0 := by
  have hp := Real.hasDerivAt_exp 0
  have hn := (hasDerivAt_id (0:ℝ)).neg.exp
  have h := (hp.sub hn).div (hp.add hn) (by simp)
  norm_num at h
  exact h

private theorem bias_scale {A : ℝ} (hA : 0 < A) :
    Tendsto (fun y : ℝ => y * bias (A / y)) atTop (𝓝 A) := by
  have hi : Tendsto (fun y : ℝ => A/y) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      by filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy using
           (show A/y ≠ 0 by positivity)⟩
  have hh := (hasDerivAt_iff_tendsto_slope.mp bias_deriv).comp hi
  refine (show Tendsto (fun y : ℝ => A * slope bias 0 (A/y)) atTop (𝓝 A) by
    simpa using hh.const_mul A).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [slope_def_field, show bias 0 = 0 by simp [bias], sub_zero, sub_zero]
  field_simp

private theorem primitive_ratio {F f : ℝ → ℝ} {a : ℝ} (hd : ∀ x, HasDerivAt F (f x) x)
    (hl : Tendsto f atTop (𝓝 a)) : Tendsto (fun x => F x / x) atTop (𝓝 a) := by
  have upper {G g : ℝ → ℝ} {L b : ℝ} (h : ∀ x, HasDerivAt G (g x) x)
      (hg : Tendsto g atTop (𝓝 L)) (hb : L < b) :
      ∀ᶠ x in atTop, G x / x < b := by
    obtain ⟨m, hm, hm'⟩ := exists_between hb
    obtain ⟨T,hT⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds hm))
    have ht : Tendsto (fun x : ℝ => (G T-m*T)/x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hm')),
      eventually_gt_atTop (0:ℝ), eventually_gt_atTop T] with x hx hx0 hxT
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope G g hxT
      (continuous_iff_continuousAt.mpr fun z => (h z).continuousAt).continuousOn
      (fun z _ => h z)
    rw [div_lt_iff₀ hx0] at hx ⊢
    have h1 := (div_lt_iff₀ (sub_pos.mpr hxT)).mp (he.symm.trans_lt (hT y hy.1.le))
    linarith only [hx, h1]
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => upper hd hl hb⟩
  have H := upper (fun t => (hd t).neg) hl.neg (neg_lt_neg hb)
  simpa only [Pi.neg_apply, neg_div, neg_lt_neg_iff] using H

/-- Invert a positive continuous speed. The clock is extended affinely to
the left of 1 only to have a global differentiable inverse. -/
private theorem clock {P : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hP : ∀ y, 1 ≤ y → 0 < P y) (hc : ContinuousOn P (Ici 1))
    (hl : Tendsto P atTop (𝓝 a)) :
    ∃ Y : ℝ → ℝ, (∀ t, 0 ≤ t → 1 ≤ Y t) ∧
      (∀ t, 0 ≤ t → HasDerivAt Y (P (Y t)) t) ∧
      Tendsto (fun t => t / Y t) atTop (𝓝 a⁻¹) := by
  let f := fun y : ℝ => (P (max 1 y))⁻¹
  have pc (y : ℝ) := hP (max 1 y) (le_max_left _ _)
  have cf : Continuous f := (hc.comp_continuous (continuous_const.max continuous_id)
    (fun y => le_max_left 1 y)).inv₀ (fun y => (pc y).ne')
  have fp (y : ℝ) : 0 < f y := inv_pos.mpr (pc y)
  have fl : Tendsto f atTop (𝓝 a⁻¹) := by
    apply (hl.inv₀ ha.ne').congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    simp [f, max_eq_right hy]
  let F := fun y : ℝ => ∫ u in (1:ℝ)..y, f u
  have hd (y : ℝ) : HasDerivAt F (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  have H : StrictMono F := strictMono_of_hasDerivAt_pos hd fp
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have hr := primitive_ratio hd fl
  have hup : Tendsto F atTop atTop := by
    have hm := half_pos (inv_pos.mpr ha)
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hm)
    filter_upwards [eventually_gt_atTop (0:ℝ),
      hr.eventually (lt_mem_nhds (half_lt_self (inv_pos.mpr ha)))] with y hy he
    exact ((lt_div_iff₀ hy).mp he).le
  have hlo : Tendsto F atBot atBot := by
    refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot (fp 1))
    filter_upwards [eventually_lt_atBot (1:ℝ)] with y hy
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F f hy hF.continuousOn (fun u _ => hd u)
    have hz1 : f z = f 1 := by simp [f, max_eq_left hz.2.le]
    rw [hz1, show F 1 = 0 by simp [F], eq_div_iff (sub_pos.mpr hy).ne'] at he
    change F y ≤ f 1 * y
    linarith only [he, fp 1]
  let E := H.orderIsoOfSurjective F (hF.surjective hup hlo)
  have he (t : ℝ) : F (E.symm t) = t := E.apply_symm_apply t
  have hY (t : ℝ) (ht : 0 ≤ t) : 1 ≤ E.symm t :=
    H.le_iff_le.mp (by rw [he, show F 1 = 0 by simp [F]]; exact ht)
  refine ⟨E.symm, hY, ?_, ?_⟩
  · intro t ht
    have hh := HasDerivAt.of_local_left_inverse E.symm.continuous.continuousAt
      (hd (E.symm t)) (fp _).ne' (Eventually.of_forall he)
    simpa only [f, max_eq_right (hY t ht), inv_inv] using hh
  · simpa only [Function.comp_def, he] using hr.comp E.symm.tendsto_atTop


/-- At a sharp group threshold, radial velocity along the character ray. -/
def rayVelocity (g h : ℝ) :=
  -2 * (1 / (4 * Real.sqrt 2 * g)) * h * bias (2 * Real.sqrt 2 * h ^ 2)

theorem rayVelocity_continuous (g : ℝ) : Continuous (rayVelocity g) := by
  unfold rayVelocity
  exact Continuous.mul (by fun_prop) (bias_continuous.comp (by fun_prop))

/-- A genuine positive solution of the reduced scalar equation on the
entire forward half-line, with its exact asymptotic equivalent in squared form. -/
theorem critical_scalar_solution (g : ℝ) (hg : 0 < g) :
    ∃ h : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 < h t) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt h (rayVelocity g (h t)) t) ∧
      Tendsto (fun t => t * h t ^ 2) atTop (𝓝 (g/2)) := by
  let A : ℝ := 2 * Real.sqrt 2
  let B : ℝ := 1 / (Real.sqrt 2 * g)
  let P := fun y : ℝ => B * (y * bias (A/y))
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hP (y : ℝ) (hy : 1 ≤ y) : 0 < P y := by
    have hy' : 0 < y := by linarith
    exact mul_pos hb (mul_pos hy' (bias_pos (div_pos ha hy')))
  have hcont : ContinuousOn P (Ici 1) := by
    have hdiv : ContinuousOn (fun y : ℝ => A / y) (Ici 1) :=
      continuousOn_const.div continuousOn_id (fun y hy => (zero_lt_one.trans_le hy).ne')
    exact continuousOn_const.mul (continuousOn_id.mul (bias_continuous.comp_continuousOn hdiv))
  obtain ⟨Y, hY, hd, hl⟩ := clock (P := P) (mul_pos hb ha) hP hcont ((bias_scale ha).const_mul B)
  have hy (t : ℝ) (ht : 0 ≤ t) : 0 < Y t := zero_lt_one.trans_le (hY t ht)
  let h := fun t : ℝ => Real.sqrt (Y t)⁻¹
  have hs (t : ℝ) (ht : 0 ≤ t) : h t ^ 2 = (Y t)⁻¹ := Real.sq_sqrt (inv_pos.mpr (hy t ht)).le
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < h t := Real.sqrt_pos.mpr (inv_pos.mpr (hy t ht))
  refine ⟨h, hpos, ?_, ?_⟩
  · intro t ht
    have hinv := (hd t ht).fun_inv (hy t ht).ne'
    have hx := hinv.sqrt (inv_pos.mpr (hy t ht)).ne'
    change HasDerivAt h (-P (Y t) / Y t ^ 2 / (2 * h t)) t at hx
    convert hx using 1
    unfold rayVelocity P B A
    rw [hs t ht, ← div_eq_mul_inv]
    apply (eq_div_iff (mul_pos (by norm_num) (hpos t ht)).ne').mpr
    have hz := hy t ht
    have he : h t ^ 2 * Y t = 1 := by rw [hs t ht, inv_mul_cancel₀ hz.ne']
    field_simp
    linear_combination -4 * bias (2 * Real.sqrt 2 / Y t) * he
  · have he : (B*A)⁻¹ = g/2 := by unfold A B; field_simp
    rw [he] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [hs t ht, div_eq_mul_inv]

#print axioms critical_scalar_solution
end
end MAIS.Decay
