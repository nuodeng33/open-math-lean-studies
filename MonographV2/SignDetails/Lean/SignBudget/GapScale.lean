module

public import SignBudget.MovingGap
public import SignBudget.Cost
public import SignBudget.LagUniform

@[expose] public section

/-!
# Exponentially moving gaps

Write t = log ((1+δ)/(1-δ)). A scale a means that log t divided by m
tends to -a log 2. We first record the sharp transition at a = 1,
then prove the comparison principle for the whole range 0 ≤ a < 1.
-/

set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Rate

structure GapScale (a : ℝ) (u : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ a
  pos : ∀ m, 0 < u m
  limit : Tendsto (fun m : ℕ => Real.log (u m) / m) atTop (𝓝 (-a * Real.log 2))

namespace GapScale

variable {a b t A B : ℝ} {u v : ℕ → ℝ} {i j : ℕ → ℕ}

def Fraction (A : ℝ) (i : ℕ → ℕ) : Prop :=
  Tendsto (fun m : ℕ => (i m:ℝ) / m) atTop (𝓝 A)

theorem logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem fraction_id : Fraction 1 id := by
  unfold Fraction
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  simp [hm.ne']

def resize (A : ℝ) (m : ℕ) : ℕ := ⌊A*(m:ℝ)⌋₊

theorem fraction_resize (h : 0 ≤ A) : Fraction A (resize A) :=
  (tendsto_nat_floor_mul_div_atTop h).comp tendsto_natCast_atTop_atTop

theorem Fraction.large (hi : Fraction A i) (h : 0 < A) : Tendsto i atTop atTop := by
  rw [←tendsto_natCast_atTop_iff (R := ℝ)]
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos h hi
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)

theorem Fraction.lt (hi : Fraction A i) (hj : Fraction B j) (hAB : A < B) :
    ∀ᶠ m in atTop, i m < j m := by
  unfold Fraction at *
  filter_upwards [hi.eventually_lt hj hAB,eventually_gt_atTop (0:ℕ)] with m hm hm'
  exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : 0 < (m:ℝ))).mp hm

theorem Fraction.sub (hj : Fraction B j) (hi : Fraction A i) (h : A < B) :
    Fraction (B-A) (fun m => j m - i m) := by
  have he := hi.lt hj h
  unfold Fraction at *
  apply (hj.sub hi).congr'
  filter_upwards [he] with m hm
  rw [Nat.cast_sub hm.le,sub_div]

private theorem rescaled {f : ℕ → ℝ} {x : ℝ}
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 x))
    (hi : Fraction A i) (hA : 0 < A) :
    Tendsto (fun m : ℕ => f (i m)/m) atTop (𝓝 (x*A)) := by
  have h' := hi.large hA
  unfold Fraction at hi
  apply ((h.comp h').mul hi).congr'
  filter_upwards [h'.eventually (eventually_gt_atTop (0:ℕ))] with m hm
  have hp : 0 < (i m:ℝ) := by exact_mod_cast hm
  dsimp
  field_simp

private def lagLoss (m : ℕ) : ℕ := 4*delay m^2+57*delay m+54

private theorem lagLoss_ratio :
    Tendsto (fun m : ℕ => (lagLoss m:ℝ)/m) atTop (𝓝 0) := by
  have hh := cost_ratio 0
  simp only [mul_zero,add_zero] at hh
  have h₁ : Tendsto (fun m : ℕ => (70:ℝ)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (hh.sub (show Tendsto (fun m : ℕ => (m:ℝ)/m) atTop (𝓝 1) from fraction_id)).sub h₁
  rw [sub_self,sub_zero] at h
  apply h.congr'
  refine Eventually.of_forall fun m => ?_
  dsimp only
  rw [← sub_div,← sub_div]
  unfold cost lagLoss
  push_cast
  ring

private theorem gapAt_min (ht : 0 < t) : min 1 t / 3 ≤ gapAt t := by
  have h : t/(2+t) ≤ gapAt t := by
    rw [gapAt,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.add_one_le_exp t]
  apply le_trans _ h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total t 1 with h'|h'
  · rw [min_eq_right h']; nlinarith
  · rw [min_eq_left h']; linarith

private theorem log_min {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h,min_eq_right (Real.log_le_log hy h)]

private def logFloor (k : ℕ) (t : ℝ) : ℝ :=
  min 0 (((k:ℝ)-lagLoss k) * Real.log 2 +
    min 0 (Real.log t) - Real.log 3) - Real.log 1024

private theorem logFloor_le (k : ℕ) (ht : 0 < t) :
    logFloor k t ≤ Real.log (squeeze k t) := by
  have h₁ : min 1 ((2:ℝ)^k*(min 1 t / 3) / 2^lagLoss k) / 1024 ≤ squeeze k t := by
    have h := lag_score_clog k (gapAt_pos ht).le
    apply le_trans _ (show 1-E k (gapAt t) ≤ squeeze k t by
      unfold squeeze
      linarith [Real.log_le_sub_one_of_pos (squeeze_E_pos k ht)])
    apply le_trans _ h
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact min_le_min le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (gapAt_min ht) (by positivity)) (by positivity))
  have he := Real.log_le_log (by positivity) h₁
  rw [Real.log_div (by positivity) (by norm_num),log_min (by norm_num) (by positivity),
    Real.log_one,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_div (by positivity) (by norm_num),log_min (by norm_num) ht,
    Real.log_one,Real.log_pow] at he
  unfold logFloor
  convert he using 1
  congr 2
  ring


private theorem logFloor_limit (hu : GapScale a u) (hi : Fraction A i) (hj : Fraction B j)
    (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun m : ℕ => logFloor (i m) (u (j m)) / m) atTop
      (𝓝 (min 0 ((A - a*B)*Real.log 2))) := by
  have hk := rescaled (f := fun n => lagLoss n) lagLoss_ratio hi hA
  have h₀ := rescaled (f := fun n => Real.log (u n)) hu.limit hj hB
  have hh (x : ℝ) : Tendsto (fun m : ℕ => x/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  unfold Fraction at hi
  have h := (hc.min ((((hi.sub hk).mul_const (Real.log 2)).add
    (hc.min h₀)).sub (hh (Real.log 3)))).sub (hh (Real.log 1024))
  have he : -a * Real.log 2 * B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hu.nonneg) logTwo.le) hB.le
  rw [zero_mul,sub_zero,min_eq_right he,sub_zero,sub_zero,
    show A * Real.log 2 + -a * Real.log 2 * B = (A - a*B)*Real.log 2 by ring] at h
  apply h.congr'
  refine Eventually.of_forall fun m => ?_
  dsimp only [logFloor]
  rw [sub_div,←min_div_div_right (by positivity : (0:ℝ) ≤ m),zero_div,
    sub_div,add_div,←min_div_div_right (by positivity : (0:ℝ) ≤ m),zero_div]
  congr 3
  ring

theorem logRate_upper (hu : GapScale a u) (m : ℕ) :
    logRate u m ≤ Real.log 2 + Real.log (u m) / m := by
  by_cases hm : m = 0
  · simp [hm,logRate,logTwo.le]
  have hm' : 0 < (m:ℝ) := by positivity
  have h' := Real.log_le_log (squeeze_pos m (hu.pos m)) (squeeze_bounds m (hu.pos m)).2
  rw [Real.log_mul (by positivity) (hu.pos m).ne',Real.log_pow] at h'
  unfold logRate
  field_simp
  linarith

theorem above (hu : GapScale a u) : IsBoundedUnder (· ≤ ·) atTop (logRate u) :=
  (hu.limit.const_add (Real.log 2)).isBoundedUnder_le.mono_le (Eventually.of_forall hu.logRate_upper)

theorem below (hu : GapScale a u) : IsBoundedUnder (· ≥ ·) atTop (logRate u) := by
  apply hu.limit.isBoundedUnder_ge.mono_ge
  exact Eventually.of_forall fun m => div_le_div_of_nonneg_right
    (Real.log_le_log (hu.pos m) (squeeze_bounds m (hu.pos m)).1) (by positivity)

theorem logRate_bounds (hu : GapScale a u) :
    min 0 ((1-a)*Real.log 2) ≤ liminf (logRate u) atTop ∧
      liminf (logRate u) atTop ≤ limsup (logRate u) atTop ∧
      limsup (logRate u) atTop ≤ (1-a)*Real.log 2 := by
  constructor
  · have h := hu.logFloor_limit fraction_id fraction_id zero_lt_one zero_lt_one
    rw [mul_one] at h
    refine h.liminf_eq.ge.trans (liminf_le_liminf ?_ h.isBoundedUnder_ge
      hu.above.isCoboundedUnder_ge)
    exact Eventually.of_forall fun m => div_le_div_of_nonneg_right
      (logFloor_le _ (hu.pos m)) (by positivity)
  · refine ⟨liminf_le_limsup hu.above hu.below,?_⟩
    have he := hu.limit.const_add (Real.log 2)
    rw [show Real.log 2 + -a * Real.log 2 = (1-a)*Real.log 2 by ring] at he
    exact (limsup_le_limsup (Eventually.of_forall hu.logRate_upper)
      hu.below.isCoboundedUnder_le he.isBoundedUnder_le).trans he.limsup_eq.le

/-- At or beyond one bit per product, both accumulation values coincide. -/
theorem threshold (hu : GapScale a u) (ha : 1 ≤ a) :
    Tendsto (logRate u) atTop (𝓝 ((1-a)*Real.log 2)) := by
  obtain ⟨hl,_,hr⟩ := hu.logRate_bounds
  rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) logTwo.le)] at hl
  exact tendsto_order.mpr
    ⟨(le_liminf_iff hu.above.isCoboundedUnder_ge hu.below).mp hl,
      (limsup_le_iff hu.below.isCoboundedUnder_le hu.above).mp hr⟩


/-- The usable fractions of the budget compare after deducting one
multiplication per input bit. Any strict slack permits a short final
cubic stage to cover subexponential fluctuations in both gaps. -/
theorem compare (hu : GapScale a u) (hv : GapScale b v)
    (hi : Fraction A i) (hj : Fraction B j) (hA : 0 < A) (hAB : A < B)
    (hab : A*(1-a) < B*(1-b)) :
    ∀ᶠ m in atTop, squeeze (i m) (u (i m)) ≤ squeeze (j m) (v (j m)) := by
  have hB := hA.trans hAB
  obtain ⟨d,hd,hd'⟩ := exists_between
    (lt_min (sub_pos.mpr hAB) (sub_pos.mpr hab))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd'
  let k := resize d
  let p (m : ℕ) := j m - i m - k m
  have hk : Fraction d k := fraction_resize hd.le
  have hp : Fraction (B-A-d) p := (hj.sub hi hAB).sub hk hd₁
  have hf := hv.logFloor_limit hp hj (sub_pos.mpr hd₁) hB
  have hₜ := rescaled (f := fun m => Real.log (u m)) hu.limit hi hA
  have h₁ : Tendsto (fun m : ℕ => (1:ℝ)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun m : ℕ =>
      (((k m:ℝ)-1)*(Real.log (3/2)/2) + logFloor (p m) (v (j m)))/m) atTop
      (𝓝 (d*(Real.log (3/2)/2) + min 0 ((B-A-d-b*B)*Real.log 2))) := by
    unfold Fraction at hk
    have hh := ((hk.sub h₁).mul_const (Real.log (3/2)/2)).add hf
    rw [sub_zero] at hh
    apply hh.congr'
    refine Eventually.of_forall fun m => ?_
    dsimp
    ring
  have hlim : -a*Real.log 2*A <
      d*(Real.log (3/2)/2) + min 0 ((B-A-d-b*B)*Real.log 2) := by
    have h₀ : -a*Real.log 2*A ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hu.nonneg) logTwo.le) hA.le
    have h₂ : -a*Real.log 2*A ≤ (B-A-d-b*B)*Real.log 2 := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) logTwo.le
    exact (le_min h₀ h₂).trans_lt (lt_add_of_pos_left _
      (mul_pos hd (div_pos (Real.log_pos (by norm_num)) (by norm_num))))
  filter_upwards [hi.lt hj hAB,hk.lt (hj.sub hi hAB) hd₁,hₜ.eventually_lt hs hlim,
    eventually_gt_atTop (0:ℕ)] with m hij hk' hval hm
  have hval' := (div_lt_div_iff_of_pos_right (by positivity : 0 < (m:ℝ))).mp hval
  have hlog : Real.log (u (i m)) ≤ Real.log (squeeze (p m + k m) (v (j m))) := by
    apply le_trans _ (Real.log_le_log (squeeze_pos _ (squeeze_pos _ (hv.pos _)))
      (squeeze_comp (p m) (k m) (hv.pos (j m))))
    apply le_trans _ (squeeze_log_gain _ (squeeze_pos _ (hv.pos _)))
    exact hval'.le.trans (add_le_add_right (logFloor_le _ (hv.pos _)) _)
  have ht := (Real.log_le_log_iff (hu.pos _) (squeeze_pos _ (hv.pos _))).mp hlog
  have hl := (squeeze_mono (i m) (hu.pos _) ht).trans
    (squeeze_comp (p m + k m) (i m) (hv.pos _))
  have he : p m + k m + i m = j m := by
    exact (congrArg (· + i m) (Nat.sub_add_cancel hk'.le)).trans (Nat.sub_add_cancel hij.le)
  rwa [he] at hl


private theorem rates_strict (hu : GapScale a u) (hv : GapScale b v) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (h : r*(1-a) < 1-b) :
    r * liminf (logRate u) atTop ≤ liminf (logRate v) atTop ∧
      r * limsup (logRate u) atTop ≤ limsup (logRate v) atTop := by
  constructor
  · have hi := fraction_resize hr.le
    have hi' := hi.large hr
    have hh := hu.compare hv hi fraction_id hr hr' (by simpa using h)
    apply le_of_forall_lt_imp_le_of_dense
    intro x hx
    have he := (le_liminf_iff hu.above.isCoboundedUnder_ge hu.below).mp le_rfl (x/r)
      ((div_lt_iff₀ hr).mpr (by rwa [mul_comm]))
    unfold Fraction at hi
    have hlim := hi.const_mul (x/r)
    rw [div_mul_cancel₀ _ hr.ne'] at hlim
    refine hlim.liminf_eq.ge.trans (liminf_le_liminf ?_ hlim.isBoundedUnder_ge
      hv.above.isCoboundedUnder_ge)
    filter_upwards [hh,hi'.eventually he,hi'.eventually (eventually_gt_atTop (0:ℕ))]
      with m hm hm' hn
    have hp : 0 < (resize r m:ℝ) := by exact_mod_cast hn
    calc
      x / r * ((resize r m:ℝ)/m) ≤ logRate u (resize r m) * ((resize r m:ℝ)/m) :=
        mul_le_mul_of_nonneg_right hm'.le (by positivity)
      _ = Real.log (squeeze (resize r m) (u (resize r m))) / m := by
        exact div_mul_div_cancel₀ hp.ne'
      _ ≤ logRate v m :=
        div_le_div_of_nonneg_right (Real.log_le_log (squeeze_pos _ (hu.pos _)) hm) (by positivity)
  · have hi := fraction_resize (inv_pos.mpr hr).le
    have hi' := hi.large (inv_pos.mpr hr)
    have hh := hu.compare hv fraction_id hi zero_lt_one (one_lt_inv₀ hr |>.mpr hr')
      (by rw [one_mul, ←div_eq_inv_mul,lt_div_iff₀ hr,mul_comm (1-a)]; exact h)
    apply le_of_forall_gt_imp_ge_of_dense
    intro y hy
    have he := (limsup_le_iff hv.below.isCoboundedUnder_le hv.above).mp le_rfl y hy
    unfold Fraction at hi
    have hlim := hi.const_mul y
    rw [mul_comm,←le_div_iff₀ hr,div_eq_mul_inv]
    refine (limsup_le_limsup ?_ hu.below.isCoboundedUnder_le
      hlim.isBoundedUnder_le).trans hlim.limsup_eq.le
    filter_upwards [hh,hi'.eventually he,hi'.eventually (eventually_gt_atTop (0:ℕ))]
      with m hm hm' hn
    have hp : 0 < (resize r⁻¹ m:ℝ) := by exact_mod_cast hn
    calc
      logRate u m ≤ Real.log (squeeze (resize r⁻¹ m) (v (resize r⁻¹ m))) / m :=
        div_le_div_of_nonneg_right (Real.log_le_log (squeeze_pos _ (hu.pos _)) hm) (by positivity)
      _ = logRate v (resize r⁻¹ m) * ((resize r⁻¹ m:ℝ)/m) := by
        exact (div_mul_div_cancel₀ hp.ne').symm
      _ ≤ y * ((resize r⁻¹ m:ℝ)/m) := mul_le_mul_of_nonneg_right hm'.le (by positivity)

/-- Both accumulation rates transfer with any affordable fraction of the budget,
including the boundary fraction by taking a limit. -/
theorem rates (hu : GapScale a u) (hv : GapScale b v) {r : ℝ}
    (ha : a < 1) (hr : 0 < r) (hr' : r ≤ 1) (h : r*(1-a) ≤ 1-b) :
    r * liminf (logRate u) atTop ≤ liminf (logRate v) atTop ∧
      r * limsup (logRate u) atTop ≤ limsup (logRate v) atTop := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[<] r) (𝓝 r) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh : ∀ᶠ x : ℝ in 𝓝[<] r,
      x * liminf (logRate u) atTop ≤ liminf (logRate v) atTop ∧
      x * limsup (logRate u) atTop ≤ limsup (logRate v) atTop := by
    filter_upwards [eventually_mem_nhdsWithin,hi.eventually_const_lt hr] with x hx hx'
    have hxr : x < r := hx
    exact hu.rates_strict hv hx' (hxr.trans_le hr')
      ((mul_lt_mul_of_pos_right hxr (sub_pos.mpr ha)).trans_le h)
  exact ⟨le_of_tendsto (hi.mul_const _) (hh.mono fun _ hx => hx.1),
    le_of_tendsto (hi.mul_const _) (hh.mono fun _ hx => hx.2)⟩

/-- The rates depend on a alone, including a = 0 and the transition at a = 1. -/
theorem invariant (hu : GapScale a u) (hv : GapScale a v) :
    liminf (logRate u) atTop = liminf (logRate v) atTop ∧
      limsup (logRate u) atTop = limsup (logRate v) atTop := by
  rcases lt_or_ge a 1 with ha|ha
  · have h := hu.rates hv ha zero_lt_one le_rfl (by simp)
    have h' := hv.rates hu ha zero_lt_one le_rfl (by simp)
    simp only [one_mul] at h h'
    exact ⟨le_antisymm h.1 h'.1,le_antisymm h.2 h'.2⟩
  · rw [(hu.threshold ha).liminf_eq,(hu.threshold ha).limsup_eq,
      (hv.threshold ha).liminf_eq,(hv.threshold ha).limsup_eq]
    exact ⟨rfl,rfl⟩

theorem antitone (hu : GapScale a u) (hv : GapScale b v) (h : a ≤ b) :
    liminf (logRate v) atTop ≤ liminf (logRate u) atTop ∧
      limsup (logRate v) atTop ≤ limsup (logRate u) atTop := by
  rcases h.eq_or_lt with he|he
  · subst b
    exact ⟨(hv.invariant hu).1.le,(hv.invariant hu).2.le⟩
  have he' := hv.limit.eventually_lt hu.limit
    (mul_lt_mul_of_pos_right (neg_lt_neg he) logTwo)
  have hle : logRate v ≤ᶠ[atTop] logRate u := by
    filter_upwards [he',eventually_gt_atTop (0:ℕ)] with m hm hm'
    have hlog := (div_lt_div_iff_of_pos_right (by positivity : 0 < (m:ℝ))).mp hm
    have ht := (Real.log_le_log_iff (hv.pos _) (hu.pos _)).mp hlog.le
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (squeeze_pos _ (hv.pos _)) (squeeze_mono _ (hv.pos _) ht)) (by positivity)
  exact ⟨liminf_le_liminf hle hv.below hu.above.isCoboundedUnder_ge,
    limsup_le_limsup hle hv.below.isCoboundedUnder_le hu.above⟩

end GapScale
end SignBudget.Rate
