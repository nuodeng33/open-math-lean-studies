module

public import O5ExponentialMode

@[expose] public section

/-! Compact Lipschitz normalization is automatic for a nonvanishing
locally Lipschitz residual. No uniform lower bound is imposed on an
infinite time tail. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_dist_le_of_norm_lower {x y : E} {m : ℝ} (hm : 0 < m)
    (hx : m ≤ ‖x‖) (hy : m ≤ ‖y‖) :
    dist (unit x) (unit y) ≤ (2/m)*dist x y := by
  have hX := hm.trans_le hx
  have hY := hm.trans_le hy
  rw [dist_eq_norm,dist_eq_norm,unit,unit]
  have hid : ‖x‖⁻¹ • x-‖y‖⁻¹ • y =
      ‖x‖⁻¹ • (x-y) + (‖x‖⁻¹-‖y‖⁻¹) • y := by
    rw [smul_sub,sub_smul]
    abel
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hX.le)]
  have h_scalar : |‖x‖⁻¹-‖y‖⁻¹| * ‖y‖ = ‖x‖⁻¹*|‖y‖-‖x‖| := by
    calc
      _ = |(‖x‖⁻¹-‖y‖⁻¹)*‖y‖| := by rw [abs_mul,abs_of_pos hY]
      _ = |‖x‖⁻¹*(‖y‖-‖x‖)| := by rw [sub_mul,mul_sub,inv_mul_cancel₀ hX.ne',inv_mul_cancel₀ hY.ne']
      _ = _ := by rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hX.le)]
  rw [h_scalar]
  have hAbs : |‖y‖-‖x‖| ≤ ‖x-y‖ := by
    simpa only [norm_sub_rev] using abs_norm_sub_norm_le y x
  have hinv : ‖x‖⁻¹ ≤ m⁻¹ := (inv_le_inv₀ hX hm).2 hx
  calc
    _ ≤ ‖x‖⁻¹*‖x-y‖ + ‖x‖⁻¹*‖x-y‖ := add_le_add_right
      (mul_le_mul_of_nonneg_left hAbs (inv_nonneg.mpr hX.le)) _
    _ = (2*‖x‖⁻¹)*‖x-y‖ := by ring
    _ ≤ (2*m⁻¹)*‖x-y‖ := by gcongr
    _ = _ := by rw [div_eq_mul_inv]

omit [InnerProductSpace ℝ E] in
theorem compactPositive_norm_lower {u : ℝ → E} {a c : ℝ}
    (hac : a ≤ c) (hu : ContinuousOn u (Icc a c))
    (hnz : ∀ t ∈ Icc a c, u t ≠ 0) :
    ∃ m > 0, ∀ t ∈ Icc a c, m ≤ ‖u t‖ := by
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc a c).Nonempty from ⟨a,left_mem_Icc.mpr hac⟩) hu.norm
  exact ⟨‖u t‖,norm_pos_iff.mpr (hnz t ht), hmin⟩

/-- The same compact Lipschitz premise controls normalized direction and
logarithmic radius of the original path. -/
theorem lipschitz_unit_and_log_on_compact {u : ℝ → E} {a c : ℝ} {C : ℝ≥0}
    (hac : a ≤ c) (hu : LipschitzOnWith C u (Icc a c))
    (hnz : ∀ t ∈ Icc a c, u t ≠ 0) :
    ∃ L R : ℝ≥0, LipschitzOnWith L (fun t => unit (u t)) (Icc a c) ∧
      LipschitzOnWith R (fun t => Real.log ‖u t‖) (Icc a c) := by
  obtain ⟨m,hm,hM⟩ := compactPositive_norm_lower hac hu.continuousOn hnz
  let K : ℝ≥0 := ⟨2/m,by positivity⟩
  let B : ℝ≥0 := ⟨m⁻¹,by positivity⟩
  refine ⟨K*C,B*C,?_,?_⟩
  · refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    calc
      _ ≤ (2/m)*dist (u x) (u y) := unit_dist_le_of_norm_lower hm (hM x hx) (hM y hy)
      _ ≤ (2/m)*(C*dist x y) := mul_le_mul_of_nonneg_left (hu.dist_le_mul x hx y hy) (by positivity)
      _ = _ := by
        change (2/m) * ((C : ℝ) * dist x y) = ((2/m) * (C : ℝ)) * dist x y
        exact (mul_assoc (2/m) (C : ℝ) (dist x y)).symm
  · have hlog : LipschitzOnWith B Real.log (Ici m) := by
      apply (convex_Ici m).lipschitzOnWith_of_nnnorm_deriv_le
      · intro x hx
        exact (Real.hasDerivAt_log (ne_of_gt (hm.trans_le hx))).differentiableAt
      · intro x hx
        have hx0 : 0 < x := hm.trans_le hx
        rw [(Real.hasDerivAt_log hx0.ne').deriv]
        change (‖x⁻¹‖₊ : ℝ) ≤ m⁻¹
        change ‖x⁻¹‖ ≤ _
        rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hx0.le)]
        exact (inv_le_inv₀ hx0 hm).2 hx
    have hnu : LipschitzOnWith C (fun t => ‖u t‖) (Icc a c) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (dist_norm_norm_le (u x) (u y)).trans (by
        rw [← dist_eq_norm]
        exact hu.dist_le_mul x hx y hy)
    exact hlog.comp hnu (fun t ht => hM t ht)

#print axioms lipschitz_unit_and_log_on_compact
end
end MAIS.O5ExponentialAngular
