module

public import SignBudget.Leading
public import SignBudget.Squeeze

@[expose] public section

/-!
# Rational endpoint order for the true minimax error

Every fixed moment has a leading term. Comparison with E forces all
normalized exponents to agree. Varying the moment then forces the
upper and lower limiting constants of E itself to agree.
-/

set_option autoImplicit false
open Polynomial Set Filter Topology
noncomputable section
namespace SignBudget.Endpoint

open Pencil Pencil.Family

def err (m : ℕ) (t : ℝ) := E m (1-Real.exp (-t))

def scaled (m : ℕ) (q t : ℝ) := err m t * Real.exp (q*t)

variable {t : ℝ} {m p : ℕ}

theorem interval (ht : 0 < t) : 0 < 1-Real.exp (-t) ∧ 1-Real.exp (-t) < 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),sub_lt_self _ (Real.exp_pos _)⟩

theorem err_pos (m : ℕ) (ht : 0 < t) : 0 < err m t :=
  positive_error _ (interval ht).1 (interval ht).2

theorem best_pos (m : ℕ) (hp : 0 < p) (ht : 0 < t) :
    0 < best m p (Real.exp (-t)) :=
  lt_of_lt_of_le (pow_pos (err_pos m ht) _)
    (score_lower m p (interval ht).1 (interval ht).2 hp)

theorem best_first (m : ℕ) (hp : 0 < p) :
    ∃ (q : ℚ) (c : ℝ), 0 < c ∧
      Tendsto (fun t : ℝ => best m p (Real.exp (-t)) * Real.exp ((q:ℝ)*t))
        atTop (𝓝 c) := by
  let u := fun t : ℝ => best m p (Real.exp (-t))
  have hc : ContinuousOn u (Ioi 0) := by
    intro t _
    apply ContinuousAt.continuousWithinAt
    have h : ContinuousAt (fun t : ℝ => Real.exp (-t)) t := by fun_prop
    exact (best_continuousAt m p hp (Real.exp_pos (-t))).comp (f := fun x : ℝ => Real.exp (-x)) h
  exact Growth.first_term (coeffs_nonzero (momentFamily m p)) (fun _ ht => best_pos m hp ht)
    hc (fun _ _ => score_equation m p _)

def rootMoment (m p : ℕ) (t : ℝ) :=
  best m p (Real.exp (-t)) ^ ((↑(2*p : ℕ) : ℝ)⁻¹)

theorem root_compare (m : ℕ) (hp : 0 < p) (ht : 0 < t) :
    err m t ≤ rootMoment m p t ∧ rootMoment m p t ≤ ratioAt m p * err m t := by
  obtain ⟨ha,hb⟩ := interval ht
  have hu := best_pos m hp ht
  have hr : 0 < width m := by unfold width; positivity
  refine ⟨?_,le_trans ?_ (precision m p ha hb hp).2⟩
  · have hh := Real.rpow_le_rpow (pow_nonneg (err_pos m ht).le _)
      (score_lower m p ha hb hp) (show 0 ≤ (↑(2*p : ℕ) : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (err_pos m ht).le (by positivity)] at hh
  · exact Real.rpow_le_rpow hu.le (locate_bounds hr (score_nonneg m p _) hu).1
      (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem root_first (m : ℕ) (hp : 0 < p) :
    ∃ (q : ℚ) (c : ℝ), 0 < c ∧
      Tendsto (fun t => rootMoment m p t * Real.exp ((q:ℝ)*t)) atTop (𝓝 c) := by
  obtain ⟨q,c,hc,h⟩ := best_first m hp
  refine ⟨q / ↑(2*p : ℕ),_, Real.rpow_pos_of_pos hc ((↑(2*p : ℕ):ℝ)⁻¹),
    (h.rpow_const (p := (↑(2*p : ℕ):ℝ)⁻¹) (Or.inl hc.ne')).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold rootMoment
  rw [Real.mul_rpow (best_pos m hp ht).le (Real.exp_pos _).le,←Real.exp_mul]
  push_cast
  congr 2
  ring

theorem loss_pos (j : ℕ) : 0 < loss j := by unfold loss; positivity

theorem dyadic_bound {m j : ℕ} (hm : m ≤ j) : ratioAt m (2^j) ≤ loss j := by
  refine le_trans ?_ (ratio_le j)
  unfold ratioAt count
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  have h : 2^m ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) hm
  gcongr

def FitsBetween (m : ℕ) (q K : ℝ) :=
  ∃ (f : ℝ → ℝ) (c : ℝ), 0 < c ∧ Tendsto f atTop (𝓝 c) ∧
    ∀ t > 0, scaled m q t ≤ f t ∧ f t ≤ K * scaled m q t

theorem comparison (m j : ℕ) (hm : m ≤ j) :
    ∃ q : ℚ, FitsBetween m q (loss j) := by
  obtain ⟨q,c,hc,h⟩ := root_first m (show 0 < 2^j by positivity)
  refine ⟨q,_,c,hc,h,?_⟩
  intro t ht
  obtain ⟨ha,hb⟩ := root_compare m (show 0 < 2^j by positivity) ht
  refine ⟨mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le,?_⟩
  rw [scaled,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hb.trans (mul_le_mul_of_nonneg_right (dyadic_bound hm) (err_pos _ ht).le))
    (Real.exp_pos _).le

theorem exponent_unique {q K : ℝ} (hk : 0 < K) (hh : FitsBetween m q K) :
    Tendsto (fun t => -Real.log (err m t) / t) atTop (𝓝 q) := by
  obtain ⟨f,c,hc,hf,h⟩ := hh
  have ht := tendsto_id (x := atTop (α := ℝ))
  have hlow : Tendsto (fun t => q-Real.log (f t)/t) atTop (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).sub ((hf.log hc.ne').div_atTop ht)
  have hu : Tendsto (fun t => q-Real.log (f t/K)/t) atTop (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).sub
      (((hf.div_const K).log (div_pos hc hk).ne').div_atTop ht)
  have hb : ∀ᶠ t in atTop, q-Real.log (f t)/t ≤ -Real.log (err m t)/t ∧
      -Real.log (err m t)/t ≤ q-Real.log (f t/K)/t := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hp : 0 < scaled m q t := mul_pos (err_pos _ ht) (Real.exp_pos _)
    have h₁ := Real.log_le_log hp (h t ht).1
    have h₂ := Real.log_le_log (div_pos (hp.trans_le (h t ht).1) hk)
      ((div_le_iff₀ hk).mpr (by rw [mul_comm]; exact (h t ht).2))
    have he : Real.log (scaled m q t) = Real.log (err m t) + q*t := by
      rw [scaled,Real.log_mul (err_pos m ht).ne' (Real.exp_pos _).ne',Real.log_exp]
    rw [he] at h₁ h₂
    constructor <;> field_simp <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end SignBudget.Endpoint
