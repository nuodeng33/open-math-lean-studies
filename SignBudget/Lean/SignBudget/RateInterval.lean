module

public import SignBudget.GapSpectrum

@[expose] public section

/-!
# Every intermediate rate is a subsequential rate

On any compact band of budget ratios strictly above one, the larger
budget eventually produces at least as much logarithmic precision as
the smaller. A missing open interval of rates would then prohibit
all sufficiently late returns from a high rate to a low one.
-/

set_option autoImplicit false
open Set Filter Topology
noncomputable section
namespace SignBudget.Rate

namespace GapScale

variable {a B r R x : ℝ} {u : ℕ → ℝ} {i j : ℕ → ℕ}

/-- Comparison along two sequences of budgets, with an arbitrary limiting
ratio above one. We insert an intermediate reference gap with a slightly
smaller budget and slightly greater input exponent. -/
theorem compare_subsequence (hu : GapScale a u) (ha : a < 1)
    (hi : Tendsto i atTop atTop) (hj : Tendsto j atTop atTop)
    (hr : Tendsto (fun m : ℕ => (j m:ℝ) / i m) atTop (𝓝 B)) (hB : 1 < B) :
    ∀ᶠ m in atTop, squeeze (i m) (u (i m)) ≤ squeeze (j m) (u (j m)) := by
  have h₀ := hu.nonneg
  have hp : 1 + a*(B-1) < B := by nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hB)]
  obtain ⟨K,hK,hKB⟩ := exists_between hp
  have hK₁ : 1 < K :=
    (le_add_of_nonneg_right (mul_nonneg h₀ (sub_nonneg.mpr hB.le))).trans_lt hK
  have hK₀ := zero_lt_one.trans hK₁
  obtain ⟨b,hb₁,hb₂⟩ := exists_between
    (show a*B/K < (K-1+a)/K from (div_lt_div_iff_of_pos_right hK₀).mpr (by linarith))
  have hb : 0 ≤ b := (div_nonneg (mul_nonneg h₀ (zero_lt_one.trans hB).le) hK₀.le).trans hb₁.le
  rw [div_lt_iff₀ hK₀] at hb₁
  rw [lt_div_iff₀ hK₀] at hb₂
  have hf := fraction_resize hK₀.le
  have hcmp := hi.eventually
    (hu.compare (reference_scale hb) fraction_id hf zero_lt_one hK₁ (by linarith))
  have hlim : Tendsto (fun m => (resize K (i m):ℝ)/i m) atTop (𝓝 K) :=
    (show Tendsto _ atTop _ from hf).comp hi
  have hleft := hlim.const_mul (-b * Real.log 2)
  have hright := (hu.limit.comp hj).mul hr
  have hl := hleft.eventually_lt hright (by
    rw [mul_right_comm, mul_right_comm (-a)]
    exact mul_lt_mul_of_pos_right (by linarith) logTwo)
  filter_upwards [hcmp,hlim.eventually_lt hr hKB,hl,hi.eventually (eventually_gt_atTop (0:ℕ)),
    hj.eventually (eventually_gt_atTop (0:ℕ))] with m hm hk hlog hi' hj'
  have hip : 0 < (i m:ℝ) := by exact_mod_cast hi'
  have hjp : 0 < (j m:ℝ) := by exact_mod_cast hj'
  have hk' : resize K (i m) ≤ j m := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right hip).mp hk).le
  have ht : referenceGap b (resize K (i m)) ≤ u (j m) := by
    rw [referenceGap,←Real.log_le_log_iff (Real.exp_pos _) (hu.pos _),Real.log_exp]
    dsimp only [Function.comp_apply] at hlog
    rw [div_mul_div_cancel₀ hjp.ne', ←mul_div_assoc] at hlog
    exact ((div_lt_div_iff_of_pos_right hip).mp hlog).le
  exact hm.trans ((squeeze_mono_budget hk' (Real.exp_pos _)).trans
    (squeeze_mono _ (Real.exp_pos _) ht))

/-- The comparison holds simultaneously across every compact ratio band. -/
theorem compare_band (hu : GapScale a u) (ha : a < 1) (hr : 1 < r) (R : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, r*m ≤ n → (n:ℝ) ≤ R*m →
      squeeze m (u m) ≤ squeeze n (u n) := by
  by_contra h
  have hb := frequently_atTop.mp (not_eventually.mp h)
  have hbad (k : ℕ) : ∃ m : ℕ, k+1 ≤ m ∧ ∃ n : ℕ, r*m ≤ n ∧ (n:ℝ) ≤ R*m ∧
      ¬squeeze m (u m) ≤ squeeze n (u n) := by
    obtain ⟨m,hm,hn⟩ := hb (k+1)
    push Not at hn
    obtain ⟨n,h₁,h₂,h₃⟩ := hn
    exact ⟨m,hm,n,h₁,h₂,not_le.mpr h₃⟩
  choose i hi j hlo hhi hno using hbad
  have hi' : Tendsto i atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hi k)) tendsto_id
  have hj' : Tendsto j atTop atTop := by
    apply tendsto_atTop_mono _ hi'
    intro k
    exact_mod_cast (le_mul_of_one_le_left (by positivity : 0 ≤ (i k:ℝ)) hr.le).trans (hlo k)
  have hmem (k : ℕ) : (j k:ℝ) / i k ∈ Icc r R := by
    have hp : 0 < (i k:ℝ) := by exact_mod_cast (Nat.zero_lt_succ k).trans_le (hi k)
    exact ⟨(le_div_iff₀ hp).mpr (hlo k),(div_le_iff₀ hp).mpr (hhi k)⟩
  obtain ⟨B,hB,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have he := hu.compare_subsequence ha (hi'.comp hφ.tendsto_atTop)
    (hj'.comp hφ.tendsto_atTop) hlim (hr.trans_le hB.1)
  obtain ⟨k,hk⟩ := he.exists
  exact hno (φ k) hk


/-- Given r > 1, round a later budget n back to a budget i with
r i ≤ n ≤ r² i. The slack makes rounding harmless at large n. -/
private theorem round_back (hr : 1 < r) :
    ∀ᶠ n : ℕ in atTop, ∃ i : ℕ, i < n ∧ r*i ≤ n ∧ (n:ℝ) ≤ r^2*i := by
  have hr₀ := zero_lt_one.trans hr
  have hlt : (r^2)⁻¹ < r⁻¹ :=
    (inv_lt_inv₀ (by positivity) hr₀).mpr (by nlinarith)
  have hh : Tendsto (fun n : ℕ => (resize r⁻¹ n:ℝ)/n) atTop (𝓝 r⁻¹) :=
    fraction_resize (inv_pos.mpr hr₀).le
  filter_upwards [hh.eventually_const_lt hlt,hh.eventually_lt_const
    (inv_lt_one_of_one_lt₀ hr),eventually_gt_atTop (0:ℕ)] with n hl hu hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨resize r⁻¹ n,?_,?_,?_⟩
  · exact_mod_cast (div_lt_one hn').mp hu
  · have hf : (resize r⁻¹ n:ℝ) ≤ r⁻¹*n := Nat.floor_le (by positivity)
    rwa [←div_eq_inv_mul,le_div_iff₀ hr₀,mul_comm] at hf
  · have h := (lt_div_iff₀ hn').mp hl
    rw [←div_eq_inv_mul,div_lt_iff₀ (by positivity : 0 < r^2),mul_comm _ (r^2)] at h
    exact h.le

private theorem frequent_between (hu : GapScale a u) (ha : a < 1) {p q : ℝ}
    (hp : liminf (logRate u) atTop < p) (hpq : p < q)
    (hq : q < limsup (logRate u) atTop) :
    ∃ᶠ m in atTop, logRate u m ∈ Ioo p q := by
  have hh := hu.logRate_bounds.1
  rw [min_eq_left (mul_nonneg (sub_nonneg.mpr ha.le) logTwo.le)] at hh
  have hp' := hh.trans_lt hp
  have hc : Tendsto (fun r : ℝ => p*r^3) (𝓝[>] 1) (𝓝 p) := by
    have h : Continuous (fun r : ℝ => p*r^3) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousAt.continuousWithinAt (s := Ioi (1:ℝ)) (x := 1)
  obtain ⟨r,hr',hrq⟩ := (eventually_mem_nhdsWithin.and (hc.eventually_lt_const hpq)).exists
  have hr : 1 < r := hr'
  have hr₀ := zero_lt_one.trans hr
  by_contra h
  have hnot := not_frequently.mp h
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((hu.compare_band ha hr (r^3)).and (hnot.and ((round_back hr).and
      (eventually_gt_atTop (0:ℕ)))))
  have hhigh := frequently_lt_of_lt_limsup hu.below.isCoboundedUnder_le hq
  have hlow := frequently_lt_of_liminf_lt hu.above.isCoboundedUnder_ge hp
  obtain ⟨m,hm,hq'⟩ := frequently_atTop.mp hhigh M
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (hM m hm).2.2.2
  have hn : ∃ n : ℕ, r*m ≤ n ∧ logRate u n ≤ p := by
    obtain ⟨n,hn,he⟩ := frequently_atTop.mp hlow ⌈r*m⌉₊
    exact ⟨n,Nat.le_of_ceil_le hn,he.le⟩
  let n := Nat.find hn
  have hn' : r*m ≤ n ∧ logRate u n ≤ p := Nat.find_spec hn
  have hmn : m < n := by
    exact_mod_cast (lt_mul_of_one_lt_left hm' hr).trans_le hn'.1
  have hN := hm.trans hmn.le
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (hM n hN).2.2.2
  have impossible (i : ℕ) (hi : M ≤ i) (hhi : q ≤ logRate u i)
      (h₁ : r*i ≤ n) (h₂ : (n:ℝ) ≤ r^3*i) : False := by
    have hip : 0 < (i:ℝ) := by exact_mod_cast (hM i hi).2.2.2
    have hcmp := Real.log_le_log (squeeze_pos _ (hu.pos i)) ((hM i hi).1 n h₁ h₂)
    have hhi' := (le_div_iff₀ hip).mp hhi
    have hlo' := (div_le_iff₀ hnp).mp hn'.2
    have hlt : p * (n:ℝ) < q*i :=
      (mul_le_mul_of_nonneg_left h₂ hp'.le).trans_lt (by
        rw [←mul_assoc]
        exact mul_lt_mul_of_pos_right hrq hip)
    exact hlt.not_ge (hhi'.trans (hcmp.trans hlo'))
  by_cases hn₃ : (n:ℝ) ≤ r^3*m
  · exact impossible m hm hq'.le hn'.1 hn₃
  obtain ⟨i,hin,hhi,hlo⟩ := (hM n hN).2.2.1
  have hmi : r*m ≤ i := by
    rw [←mul_le_mul_iff_right₀ (by positivity : 0 < r^2),←mul_assoc,←pow_succ]
    exact (le_of_not_ge hn₃).trans hlo
  have hi : M ≤ i := hm.trans (by exact_mod_cast (lt_mul_of_one_lt_left hm' hr).le.trans hmi)
  have hp'' : p < logRate u i := lt_of_not_ge fun h => Nat.find_min hn hin ⟨hmi,h⟩
  have hhi' : q ≤ logRate u i := le_of_not_gt fun h => (hM i hi).2.1 ⟨hp'',h⟩
  exact impossible i hi hhi' hhi (hlo.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le (by decide : 2 ≤ 3)) (by positivity)))


/-- All intermediate logarithmic rates occur, even for an oscillating
input gap with a well-defined exponent. -/
theorem cluster_logRate (hu : GapScale a u) :
    MapClusterPt x atTop (logRate u) ↔
    x ∈ Icc (liminf (logRate u) atTop) (limsup (logRate u) atTop) := by
  constructor
  · exact fun hx => ⟨hx.liminf_le hu.below,hx.le_limsup hu.above⟩
  rintro ⟨hl,hr⟩
  rcases hl.eq_or_lt with he|hl
  · rw [←he]
    exact MapClusterPt.liminf hu.above.isCoboundedUnder_ge hu.below
  rcases hr.eq_or_lt with he|hr
  · rw [he]
    exact MapClusterPt.limsup hu.below.isCoboundedUnder_le hu.above
  have ha : a < 1 := by
    by_contra! h
    have hlim := hu.threshold h
    rw [hlim.liminf_eq] at hl
    rw [hlim.limsup_eq] at hr
    exact hl.not_ge hr.le
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨l,r,⟨hl',hr'⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨p,hp,hpx⟩ := exists_between (max_lt hl hl')
  obtain ⟨q,hqx,hq⟩ := exists_between (lt_min hr hr')
  obtain ⟨hp,hp'⟩ := max_lt_iff.mp hp
  obtain ⟨hq,hq'⟩ := lt_min_iff.mp hq
  exact (hu.frequent_between ha hp (hpx.trans hqx) hq).mono
    fun _ h => hsub ⟨hp'.trans h.1,h.2.trans hq'⟩

theorem cluster_rates (hu : GapScale a u) :
    MapClusterPt x atTop (fun m => pointRate (u m) m) ↔
    x ∈ Icc ((2:ℝ)^lowerCurve a) ((2:ℝ)^upperCurve a) := by
  have he : (fun m => pointRate (u m) m) = Real.exp ∘ logRate u := by
    funext m
    simp only [pointRate,logRate,Function.comp_apply,div_eq_mul_inv,
      Real.rpow_def_of_pos (squeeze_pos _ (hu.pos m))]
  obtain ⟨hl,hr⟩ := hu.accumulation
  rw [he,←hl,←hr,he]
  have hab : IsBoundedUnder (· ≤ ·) atTop (Real.exp ∘ logRate u) := by
    obtain ⟨M,hM⟩ := hu.above
    exact isBoundedUnder_of_eventually_le
      ((eventually_map.mp hM).mono fun m hm => Real.exp_le_exp.mpr hm)
  have hbe := isBoundedUnder_of_eventually_ge
    (show ∀ᶠ m in atTop, 0 ≤ (Real.exp ∘ logRate u) m from
      Eventually.of_forall fun m => (Real.exp_pos _).le)
  constructor
  · exact fun h => ⟨h.liminf_le hbe,h.le_limsup hab⟩
  rw [←Real.exp_monotone.map_liminf_of_continuousAt _ Real.continuous_exp.continuousAt
        hu.above.isCoboundedUnder_ge hu.below,
      ←Real.exp_monotone.map_limsup_of_continuousAt _ Real.continuous_exp.continuousAt
        hu.above hu.below.isCoboundedUnder_le]
  rintro ⟨hx,hy⟩
  have hxp := (Real.exp_pos _).trans_le hx
  have hx' : Real.log x ∈ Icc (liminf (logRate u) atTop) (limsup (logRate u) atTop) := by
    exact ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx,
      by simpa only [Real.log_exp] using Real.log_le_log hxp hy⟩
  have hm := MapClusterPt.continuousAt_comp Real.continuous_exp.continuousAt
    (hu.cluster_logRate.mpr hx')
  rwa [Real.exp_log hxp] at hm

end GapScale

theorem cluster_spectrum {D : ℕ → ℝ} {a x : ℝ} (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1)
    (ha : 0 ≤ a)
    (h : Tendsto (fun m : ℕ => Real.log (inputLog (D m)) / m) atTop (𝓝 (-a * Real.log 2))) :
    MapClusterPt x atTop (fun m => errorBase m (D m)) ↔
      x ∈ Icc ((2:ℝ)^lowerCurve a) ((2:ℝ)^upperCurve a) := by
  have hs : GapScale a (fun m => inputLog (D m)) :=
    ⟨ha,fun m => inputLog_pos (hD m).1 (hD m).2,h⟩
  have he := hs.cluster_rates (x := x)
  simp only [fun m => pointRate_inputLog m (hD m).1 (hD m).2] at he
  exact he

theorem fixed_cluster_spectrum {δ x : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    MapClusterPt x atTop (fun m => errorBase m δ) ↔
      x ∈ Icc ((2:ℝ)^lowerCurve 0) ((2:ℝ)^upperCurve 0) := by
  apply cluster_spectrum (D := fun _ => δ) (fun _ => ⟨hd,h1⟩) le_rfl
  rw [neg_zero,zero_mul]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem exponential_cluster_spectrum {D : ℕ → ℝ} {a x : ℝ}
    (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (ha : 0 < a)
    (h : Tendsto (fun m : ℕ => Real.log (D m) / m) atTop (𝓝 (-a * Real.log 2))) :
    MapClusterPt x atTop (fun m => errorBase m (D m)) ↔
      x ∈ Icc ((2:ℝ)^lowerCurve a) ((2:ℝ)^upperCurve a) :=
  cluster_spectrum hD ha.le (inputLog_scale hD ha h)

end SignBudget.Rate
