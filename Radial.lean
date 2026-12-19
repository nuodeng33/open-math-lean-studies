module

public import Optimality

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

def direction (y : E) : E := ‖y‖⁻¹ • y

theorem dir_norm (hy : 0 < ‖y‖) : ‖direction y‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hy.ne']

theorem dir_scale (hy : 0 < ‖y‖) : ‖y‖ • direction y = y := smul_inv_smul₀ hy.ne' _

theorem dir_inner (hy : 0 < ‖y‖) : ⟪y, direction y⟫ = ‖y‖ := by
  rw [direction, real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
    ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]

def radial (lam r : ℝ) : ℝ := r ^ 2 / ((2 : ℕ) : ℝ) - max (r - lam) 0 ^ 2 / ((2 : ℕ) : ℝ)

theorem radial_low {r : ℝ} (h : r ≤ lam) : radial lam r = r ^ 2 / 2 := by
  simp [radial, max_eq_right (sub_nonpos.mpr h)]

theorem radial_high {r : ℝ} (h : lam ≤ r) : radial lam r = lam * r - lam ^ 2 / 2 := by
  rw [radial, max_eq_left (sub_nonneg.mpr h)]
  ring

theorem radial_nonneg {r : ℝ} (hl : 0 < lam) : 0 ≤ radial lam r := by
  rcases le_total r lam with h|h
  · rw [radial_low h]; positivity
  rw [radial_high h]
  nlinarith

theorem dual_radius_le {v : E} (hv : ‖v‖ ≤ lam) : dual y v ≤ radial lam ‖y‖ := by
  unfold dual
  rcases le_total ‖y‖ lam with h|h
  · rw [radial_low h]
    nlinarith [cs v y, sq_nonneg (‖y‖ - ‖v‖)]
  rw [radial_high h]
  nlinarith [cs v y, sq_nonneg (lam - ‖v‖), mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h)]

def clip (lam : ℝ) (y : E) : E := min ‖y‖ lam • direction y

theorem clip_small (h : ‖y‖ ≤ lam) : clip lam y = y := by
  by_cases hy : y = 0
  · simp [hy, clip, direction]
  rw [clip, min_eq_left h, dir_scale (norm_pos_iff.mpr hy)]

theorem clip_large (h : lam ≤ ‖y‖) : clip lam y = lam • direction y := by
  rw [clip, min_eq_right h]

theorem clip_norm (hl : 0 < lam) : ‖clip lam y‖ ≤ lam := by
  rcases le_total ‖y‖ lam with h|h
  · rwa [clip_small h]
  rw [clip_large h, norm_smul, dir_norm (hl.trans_le h), mul_one,
    Real.norm_eq_abs, abs_of_pos hl]

theorem clip_dual (hl : 0 < lam) : dual y (clip lam y) = radial lam ‖y‖ := by
  unfold dual
  rcases le_total ‖y‖ lam with h|h
  · rw [clip_small h, real_inner_self_eq_norm_sq, radial_low h]; ring
  rw [clip_large h, real_inner_smul_left, real_inner_comm, dir_inner (hl.trans_le h),
    norm_smul, dir_norm (hl.trans_le h), mul_one, Real.norm_eq_abs, abs_of_pos hl, radial_high h]

theorem radius_feasible {v : E} (hv : ‖v‖ ≤ lam) : Feasible lam U v := by
  intro i
  exact (cs _ _).trans (by simpa using hv)

theorem radial_bound (hl : 0 < lam) : radial lam ‖y‖ ≤ loss lam y U :=
  (clip_dual (y := y) hl).symm.trans_le (dual_le_loss hl (radius_feasible (clip_norm hl)))

theorem directional_bound {d : ℝ} (hl : 0 < lam) (hd : 0 < d) (hz : 0 ≤ z)
    (h : ∀ i, 0 < z i → ⟪direction y, (U i : E)⟫ ≤ d) :
    radial (lam/d) ‖y‖ ≤ cost lam y U z := by
  rw [← clip_dual (div_pos hl hd)]
  apply gap_nonneg hz
  intro i hi
  rw [clip, real_inner_smul_left]
  exact (mul_le_mul_of_nonneg_left (h i hi)
    (le_min (norm_nonneg _) (div_pos hl hd).le)).trans
    ((le_div_iff₀ hd).mp (min_le_right _ _))

theorem directional_gap {r d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hl : 0 < lam)
    (h : lam ≤ d*r) : radial (lam/d) r - radial lam r =
    lam * (1 / d - 1) * (r - lam * (1 + 1 / d) / 2) := by
  have hr : lam/d ≤ r := (div_le_iff₀ hd).mpr (by rwa [mul_comm])
  have hr' : lam ≤ r := le_trans ((le_div_iff₀ hd).mpr (by nlinarith)) hr
  rw [radial_high hr, radial_high hr']
  ring

theorem low_unique (hl : 0 < lam) (hy : ‖y‖ ≤ lam) :
    Minimizes lam y U z ↔ z = 0 := by
  have h : Minimizes lam y U 0 :=
    ⟨le_rfl, le_antisymm (cost_zero.trans_le ((radial_low hy).symm.trans_le (radial_bound hl)))
      (loss_le hl le_rfl)⟩
  refine ⟨fun hz => ?_, fun e => e.symm ▸ h⟩
  have hfit := unique_fit hl hz h
  have he := hz.2.trans h.2.symm
  unfold cost at he
  rw [hfit, add_right_inj, show mass (0 : Code m) = 0 from by simp [mass],
    mul_zero] at he
  have hm := (mul_eq_zero.mp he).resolve_left hl.ne'
  exact funext fun i => le_antisymm ((le_mass hz.1 i).trans_eq hm) (hz.1 i)

theorem radial_residual_iff (hl : 0 < lam) (hz : Minimizes lam y U z) :
    loss lam y U = radial lam ‖y‖ ↔ ‖y - fit U z‖ ≤ lam := by
  refine ⟨fun he => ?_, fun hv => le_antisymm ((dual_eq hl hz).symm.trans_le
    (dual_radius_le hv)) (radial_bound hl)⟩
  have h := (gap_zero hz.1 (radius_feasible (clip_norm (y := y) hl))).mp
    (hz.2.trans (he.trans (clip_dual hl).symm))
  rw [h.1]
  exact clip_norm hl

theorem used_on_ray (hl : 0 < lam) (hz : Minimizes lam y U z)
    (he : loss lam y U = radial lam ‖y‖) (j : Fin m) (hj : 0 < z j) :
    lam < ‖y‖ ∧ (U j : E) = direction y := by
  have hy : lam < ‖y‖ := by
    by_contra! hf
    simp [(low_unique hl hf).mp hz] at hj
  have h := (gap_zero hz.1 (radius_feasible (clip_norm (y := y) hl))).mp
    (hz.2.trans (he.trans (clip_dual hl).symm))
  have hs := h.2 j hj
  rw [clip_large hy.le, real_inner_smul_left] at hs
  have hs' : ⟪direction y, (U j : E)⟫ = 1 := mul_left_cancel₀ hl.ne' (by rw [hs, mul_one])
  refine ⟨hy, Eq.symm (sub_eq_zero.mp (norm_eq_zero.mp ?_))⟩
  have hs'' := norm_sub_sq_real (direction y) (U j : E)
  rw [dir_norm (hl.trans hy), unit_norm, hs'] at hs''
  nlinarith

theorem high_single (hl : 0 < lam) (hy : lam < ‖y‖)
    (j : Fin m) (hj : (U j : E) = direction y) :
    Minimizes lam y U (Pi.single j (‖y‖ - lam)) ∧ loss lam y U = radial lam ‖y‖ := by
  have hz : 0 ≤ (Pi.single j (‖y‖ - lam) : Code m) := by
    intro i
    by_cases e : i = j <;> simp [Pi.single_apply, e, hy.le]
  have he : cost lam y U (Pi.single j (‖y‖ - lam)) = radial lam ‖y‖ := by
    rw [cost, fit_single, mass_single, hj, sub_smul, dir_scale (hl.trans hy), sub_sub_cancel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hl, dir_norm (hl.trans hy), radial_high hy.le]
    ring
  have he' := le_antisymm ((loss_le hl hz).trans_eq he) (radial_bound hl)
  exact ⟨⟨hz,he.trans he'.symm⟩,he'⟩

theorem radial_iff (hl : 0 < lam) :
    loss lam y U = radial lam ‖y‖ ↔ (lam < ‖y‖ → ∃ i, (U i : E) = direction y) := by
  constructor
  · intro he hy
    obtain ⟨z,hz⟩ := min_exists hl y U
    by_contra! h
    have hn : z = 0 := by
      funext i
      exact le_antisymm (le_of_not_gt (fun hi => h i (used_on_ray hl hz he i hi).2)) (hz.1 i)
    have hv := (radial_residual_iff hl hz).mp he
    simp [hn, fit, not_le.mpr hy] at hv
  intro h
  rcases le_or_gt ‖y‖ lam with hy|hy
  · rw [← ((low_unique (U := U) hl hy).mpr rfl).2, cost_zero, radial_low hy]
  obtain ⟨i,hi⟩ := h hy
  exact (high_single hl hy i hi).2

end Dictionary
