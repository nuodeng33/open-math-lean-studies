module

public import SignBudget.GapScale

@[expose] public section

/-!
# The lower and upper logarithmic rate curves

The input exponent a is in bits per product. The two curves give the
base-two logarithms of the accumulation rates of (-log E)^(1/m).
They are nonincreasing, 1-Lipschitz, and both equal 1-a for a ≥ 1.
Below the threshold their ratios to 1-a are nondecreasing.
-/

set_option autoImplicit false
open Set Filter Topology
noncomputable section
namespace SignBudget.Rate

open GapScale

variable {a b δ : ℝ} {u : ℕ → ℝ}

def referenceGap (a : ℝ) (m : ℕ) := Real.exp (-a * Real.log 2 * m)

theorem reference_scale (ha : 0 ≤ a) : GapScale a (referenceGap a) := by
  refine ⟨ha,fun _ => Real.exp_pos _,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  simp only [referenceGap,Real.log_exp]
  exact (mul_div_cancel_right₀ _ (by positivity : (m:ℝ) ≠ 0)).symm

def lowerCurve (a : ℝ) := liminf (logRate (referenceGap a)) atTop / Real.log 2
def upperCurve (a : ℝ) := limsup (logRate (referenceGap a)) atTop / Real.log 2

theorem curve_bounds (ha : 0 ≤ a) :
    min 0 (1-a) ≤ lowerCurve a ∧ lowerCurve a ≤ upperCurve a ∧ upperCurve a ≤ 1-a := by
  obtain ⟨hl,hm,hr⟩ := (reference_scale ha).logRate_bounds
  unfold lowerCurve upperCurve
  refine ⟨(le_div_iff₀ logTwo).mpr ?_,(div_le_div_iff_of_pos_right logTwo).mpr hm,
    (div_le_iff₀ logTwo).mpr hr⟩
  rwa [min_mul_of_nonneg _ _ logTwo.le,zero_mul]

theorem curves_threshold (ha : 1 ≤ a) : lowerCurve a = 1-a ∧ upperCurve a = 1-a := by
  obtain ⟨hl,hm,hr⟩ := curve_bounds (zero_le_one.trans ha)
  rw [min_eq_right (sub_nonpos.mpr ha)] at hl
  exact ⟨le_antisymm (hm.trans hr) hl,le_antisymm hr (hl.trans hm)⟩

theorem curves_antitone (ha : 0 ≤ a) (h : a ≤ b) :
    lowerCurve b ≤ lowerCurve a ∧ upperCurve b ≤ upperCurve a := by
  obtain ⟨hl,hr⟩ := (reference_scale ha).antitone (reference_scale (ha.trans h)) h
  exact ⟨(div_le_div_iff_of_pos_right logTwo).mpr hl,
    (div_le_div_iff_of_pos_right logTwo).mpr hr⟩

/-- The fraction of the ideal remaining exponent achieved by each
curve can only increase as the gap exponent approaches one. -/
theorem curves_transfer (ha : 0 ≤ a) (h : a ≤ b) (hb : b < 1) :
    (1-b)/(1-a)*lowerCurve a ≤ lowerCurve b ∧ (1-b)/(1-a)*upperCurve a ≤ upperCurve b := by
  have h₁ := sub_pos.mpr (h.trans_lt hb)
  have h₂ := sub_pos.mpr hb
  obtain ⟨hl,hr⟩ := (reference_scale ha).rates (reference_scale (ha.trans h))
    (h.trans_lt hb) (div_pos h₂ h₁) ((div_le_one h₁).mpr (by linarith))
    (div_mul_cancel₀ _ h₁.ne').le
  unfold lowerCurve upperCurve
  rw [←mul_div_assoc,←mul_div_assoc]
  exact ⟨(div_le_div_iff_of_pos_right logTwo).mpr hl,
    (div_le_div_iff_of_pos_right logTwo).mpr hr⟩

private theorem drop (ha : 0 ≤ a) (h : a ≤ b) :
    lowerCurve a - lowerCurve b ≤ b-a ∧ upperCurve a - upperCurve b ≤ b-a := by
  obtain ⟨_,hm,hr⟩ := curve_bounds ha
  rcases lt_or_ge b 1 with hb|hb
  · obtain ⟨h₁,h₂⟩ := curves_transfer ha h hb
    have he {x y : ℝ} (hx : x ≤ 1-a) (hy : (1-b)/(1-a)*x ≤ y) : x-y ≤ b-a := by
      have hpos := sub_pos.mpr (h.trans_lt hb)
      rw [div_mul_eq_mul_div,div_le_iff₀ hpos] at hy
      rw [←mul_le_mul_iff_left₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h)]
    exact ⟨he (hm.trans hr) h₁,he hr h₂⟩
  · rw [(curves_threshold hb).1,(curves_threshold hb).2]
    constructor <;> linarith

private theorem lipschitz_of_drop {f : ℝ → ℝ}
    (h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f b ≤ f a ∧ f a - f b ≤ b-a) :
    LipschitzOnWith 1 f (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with h'|h'
  · obtain ⟨hl,hr⟩ := h x y hx h'
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonpos (sub_nonpos.mpr h')]
    linarith
  · obtain ⟨hl,hr⟩ := h y x hy h'
    rw [abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonneg (sub_nonneg.mpr h')]
    linarith

theorem curves_lipschitz :
    LipschitzOnWith 1 lowerCurve (Ici 0) ∧ LipschitzOnWith 1 upperCurve (Ici 0) :=
  ⟨lipschitz_of_drop (fun _ _ hx h => ⟨(curves_antitone hx h).1,(drop hx h).1⟩),
    lipschitz_of_drop (fun _ _ hx h => ⟨(curves_antitone hx h).2,(drop hx h).2⟩)⟩


private theorem logCurve_eq (hu : GapScale a u) :
    liminf (logRate u) atTop = Real.log 2 * lowerCurve a ∧
    limsup (logRate u) atTop = Real.log 2 * upperCurve a := by
  obtain ⟨hl,hr⟩ := hu.invariant (reference_scale hu.nonneg)
  unfold lowerCurve upperCurve
  rw [hl,hr,mul_div_cancel₀ _ logTwo.ne',mul_div_cancel₀ _ logTwo.ne']
  exact ⟨rfl,rfl⟩

theorem GapScale.accumulation (hu : GapScale a u) :
    liminf (fun m => pointRate (u m) m) atTop = (2:ℝ) ^ lowerCurve a ∧
    limsup (fun m => pointRate (u m) m) atTop = (2:ℝ) ^ upperCurve a := by
  have he : (fun m => pointRate (u m) m) = Real.exp ∘ logRate u := by
    funext m
    simp only [Function.comp_apply,pointRate,logRate,
      Real.rpow_def_of_pos (squeeze_pos _ (hu.pos _)),div_eq_mul_inv]
  obtain ⟨hl,hr⟩ := logCurve_eq hu
  rw [he,←Real.exp_monotone.map_liminf_of_continuousAt _
        Real.continuous_exp.continuousAt hu.above.isCoboundedUnder_ge hu.below,
      ←Real.exp_monotone.map_limsup_of_continuousAt _
        Real.continuous_exp.continuousAt hu.above hu.below.isCoboundedUnder_le,
      hl,hr,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨rfl,rfl⟩

variable {D : ℕ → ℝ}

/-- The original error for an arbitrary moving gap. -/
theorem moving_spectrum (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ a)
    (h : Tendsto (fun m : ℕ => Real.log (inputLog (D m)) / m) atTop (𝓝 (-a * Real.log 2))) :
    liminf (fun m => errorBase m (D m)) atTop = (2:ℝ) ^ lowerCurve a ∧
    limsup (fun m => errorBase m (D m)) atTop = (2:ℝ) ^ upperCurve a := by
  have hs : GapScale a (fun m => inputLog (D m)) :=
    ⟨ha,fun m => inputLog_pos (hD m).1 (hD m).2,h⟩
  have he := hs.accumulation
  simp only [fun m => pointRate_inputLog m (hD m).1 (hD m).2] at he
  exact he

theorem fixed_spectrum (hd : 0 < δ) (h1 : δ < 1) :
    liminf (fun m => errorBase m δ) atTop = (2:ℝ) ^ lowerCurve 0 ∧
    limsup (fun m => errorBase m δ) atTop = (2:ℝ) ^ upperCurve 0 := by
  apply moving_spectrum (D := fun _ => δ) (fun _ => ⟨hd,h1⟩) le_rfl
  simp only [neg_zero,zero_mul]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- For a positive exponent the hypothesis can equivalently be imposed
directly on log δ. -/
theorem inputLog_scale (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (ha : 0 < a)
    (h : Tendsto (fun m : ℕ => Real.log (D m) / m) atTop (𝓝 (-a * Real.log 2))) :
    Tendsto (fun m : ℕ => Real.log (inputLog (D m)) / m) atTop (𝓝 (-a * Real.log 2)) := by
  have h₀ : -a * Real.log 2 < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha) logTwo
  have hc (x : ℝ) : Tendsto (fun m : ℕ => x/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : ∀ᶠ m in atTop, D m ≤ 1/2 := by
    filter_upwards [h.eventually_lt (hc (Real.log (1/2))) h₀,eventually_gt_atTop (0:ℕ)]
      with m hm hm'
    exact (Real.log_le_log_iff (hD _).1 (by norm_num)).mp
      ((div_lt_div_iff_of_pos_right (by positivity : 0 < (m:ℝ))).mp hm).le
  have hu := (hc (Real.log 4)).add h
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu
  · refine Eventually.of_forall fun m => ?_
    obtain ⟨hl,hr⟩ := hD m
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log hl
    rw [inputLog,Real.log_div (by positivity) (sub_pos.mpr hr).ne']
    linarith [Real.log_nonneg (show 1 ≤ 1 + D m by linarith),
      Real.log_le_sub_one_of_pos (sub_pos.mpr hr)]
  · filter_upwards [he] with m hm
    obtain ⟨hl,hr⟩ := hD m
    rw [←add_div,←Real.log_mul (by norm_num) hl.ne']
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log (inputLog_pos hl hr)
    apply le_trans (Real.log_le_sub_one_of_pos (div_pos (by positivity) (sub_pos.mpr hr)))
    rw [sub_le_iff_le_add,div_le_iff₀ (sub_pos.mpr hr)]
    nlinarith

theorem exponential_spectrum (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (ha : 0 < a)
    (h : Tendsto (fun m : ℕ => Real.log (D m) / m) atTop (𝓝 (-a * Real.log 2))) :
    liminf (fun m => errorBase m (D m)) atTop = (2:ℝ) ^ lowerCurve a ∧
    limsup (fun m => errorBase m (D m)) atTop = (2:ℝ) ^ upperCurve a :=
  moving_spectrum hD ha.le (inputLog_scale hD ha h)

theorem exponential_threshold (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (ha : 1 ≤ a)
    (h : Tendsto (fun m : ℕ => Real.log (D m) / m) atTop (𝓝 (-a * Real.log 2))) :
    Tendsto (fun m => errorBase m (D m)) atTop (𝓝 ((2:ℝ) ^ (1-a))) := by
  have hs : GapScale a (fun m => inputLog (D m)) :=
    ⟨zero_le_one.trans ha,fun m => inputLog_pos (hD m).1 (hD m).2,
      inputLog_scale hD (zero_lt_one.trans_le ha) h⟩
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm]
  apply (hs.threshold ha).rexp.congr'
  refine Eventually.of_forall fun m => ?_
  dsimp only
  rw [←pointRate_inputLog m (hD m).1 (hD m).2]
  simp only [pointRate,logRate,Real.rpow_def_of_pos (squeeze_pos _ (hs.pos m)),div_eq_mul_inv]

end SignBudget.Rate
