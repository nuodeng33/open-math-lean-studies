module

public import MatrixCertificates.DegreeSixAlgebraic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Asymptotics.Basic

/-! SECOND-TERM.md, formula (1). These are equivalences of the three
asymptotic formulations for the actual real circuit boundary. They do
not prove either substantive estimate on the deficit. -/

@[expose] public section

namespace MultiplicationBudget.SecondTerm
open AlgebraicBoundary Filter Asymptotics
noncomputable section

/-- Real subtraction avoids truncating the deficit at small budgets. -/
def deficit (m : ℕ) : ℝ := (m : ℝ)^2 - (d m : ℝ)
def T (m : ℕ) : ℝ := Real.logb 2 (m : ℝ)
def V (m : ℕ) : ℝ := Real.logb 2 (T m)
def scale (m : ℕ) : ℝ := (m : ℝ)^2 / (T m)^2
def leading (m : ℕ) : ℝ := (m : ℝ)^2 / (T m + V m)
def expansion (m : ℕ) : ℝ := (m : ℝ)^2 / T m - (m : ℝ)^2 * V m / (T m)^2
def normalized (m : ℕ) : ℝ := (m : ℝ)^2 / deficit m - (T m + V m)

def Fractional : Prop := (fun m => deficit m - leading m) =O[atTop] scale
def TwoTerm : Prop := (fun m => deficit m - expansion m) =O[atTop] scale
def BoundedRemainder : Prop := normalized =O[atTop] (fun _ => (1:ℝ))

/-- The two quantities in the monograph are related by a signed identity. -/
theorem deficit_decomposition (m : ℕ) :
    deficit m = (m : ℝ)^2 - (D m : ℝ) + (gap m : ℝ) := by
  have h : (d m : ℝ) + (gap m : ℝ) = (D m : ℝ) := by exact_mod_cast d_add_gap m
  rw [deficit, ← h]
  ring

theorem T_atTop : Tendsto T atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop

private theorem log_bounds :
    ∀ᶠ m : ℕ in atTop, 0 < T m ∧ T m ≤ T m + V m ∧ T m + V m ≤ 2 * T m ∧
      (V m)^2 ≤ T m := by
  have sq := T_atTop.eventually
    ((Real.isLittleO_pow_logb_id_atTop (b := 2) (n := 2)).bound (by norm_num : (0:ℝ) < 1))
  filter_upwards [T_atTop.eventually (eventually_ge_atTop 1), sq] with m ht hv
  have ht' : 0 < T m := by linarith
  have hv' : 0 ≤ V m := Real.logb_nonneg (by norm_num) ht
  have hsq : (V m)^2 ≤ T m := by
    simpa only [Real.norm_eq_abs, id_eq, one_mul, abs_of_nonneg (sq_nonneg (Real.logb 2 (T m))),
      abs_of_pos ht', V] using hv
  exact ⟨ht', by linarith, by nlinarith [sq_nonneg (V m - 1)], hsq⟩

theorem truncation_error : (fun m => leading m - expansion m) =O[atTop] scale := by
  apply isBigO_iff.mpr
  refine ⟨1, ?_⟩
  filter_upwards [log_bounds] with m h
  obtain ⟨ht,hb,_,hv⟩ := h
  have hp : 0 < T m + V m := ht.trans_le hb
  have identity : leading m - expansion m = scale m * ((V m)^2 / (T m + V m)) := by
    unfold leading expansion scale
    field_simp
    ring
  have bound := (div_le_one hp).mpr (hv.trans hb)
  rw [identity, norm_mul, Real.norm_eq_abs ((V m)^2 / _), abs_of_nonneg (by positivity),
      one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) bound

theorem fractional_iff_two_term : Fractional ↔ TwoTerm := by
  unfold Fractional TwoTerm
  constructor
  · intro h
    convert h.add truncation_error using 1
    funext m
    ring
  · intro h
    convert h.sub truncation_error using 1
    funext m
    ring

private theorem inverse_bound {a x t b c : ℝ} (ha : 0 < a) (ht : 0 < t) (hc : 0 < c)
    (tb : t ≤ b) (bt : b ≤ 2*t) (ct : 4*c ≤ t)
    (h : |x - a/b| ≤ c * (a/t^2)) :
    0 < x ∧ |a/x - b| ≤ 8*c := by
  have hb := ht.trans_le tb
  have err : c * (a/t^2) ≤ a/(4*t) := by
    field_simp
    linarith
  have lower := div_le_div_of_nonneg_left ha.le hb bt
  have hx : a/(4*t) ≤ x := by
    have e : a/(2*t) = 2*(a/(4*t)) := by ring
    linarith [(abs_le.mp h).1]
  have px : 0 < x := lt_of_lt_of_le (by positivity) hx
  refine ⟨px, (mul_le_mul_iff_left₀ px).mp ?_⟩
  calc
    _ = |(a/x - b)*x| := by rw [abs_mul, abs_of_pos px]
    _ = |x-a/b| * b := by
      rw [show (a/x-b)*x = -((x-a/b)*b) by field_simp; ring,
          abs_neg, abs_mul, abs_of_pos hb]
    _ ≤ (c * (a/t^2)) * (2*t) := mul_le_mul h bt hb.le (by positivity)
    _ = 8*c * (a/(4*t)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

private theorem quotient_bound {a x t b c : ℝ} (ha : 0 < a) (ht : 0 < t) (hc : 0 < c)
    (tb : t ≤ b) (ct : 2*c ≤ t) (h : |a/x - b| ≤ c) :
    |x - a/b| ≤ 2*c * (a/t^2) := by
  have hb := ht.trans_le tb
  have hlo : t/2 ≤ a/x := by linarith [(abs_le.mp h).1]
  have hq : 0 < a/x := lt_of_lt_of_le (by positivity) hlo
  have nx : x ≠ 0 := by intro ex; simp [ex] at hq
  apply (mul_le_mul_iff_left₀ (mul_pos hq hb)).mp
  calc
    _ = |(x-a/b)*((a/x)*b)| := by rw [abs_mul, abs_of_pos (mul_pos hq hb)]
    _ = |a/x-b| * a := by
      rw [show (x-a/b)*((a/x)*b) = -((a/x-b)*a) by field_simp; ring,
          abs_neg, abs_mul, abs_of_pos ha]
    _ ≤ c*a := mul_le_mul_of_nonneg_right h ha.le
    _ = (2*c * (a/t^2)) * ((t/2)*t) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hlo tb ht.le hq.le) (by positivity)

theorem positive_and_bounded (h : Fractional) :
    (∀ᶠ m : ℕ in atTop, 0 < deficit m) ∧ BoundedRemainder := by
  obtain ⟨c,hc,bound⟩ := isBigO_iff'.mp h
  have both : ∀ᶠ m : ℕ in atTop, 0 < deficit m ∧ |normalized m| ≤ 8*c := by
    filter_upwards [bound, log_bounds, T_atTop.eventually (eventually_ge_atTop (4*c)),
      eventually_gt_atTop 0] with m he ht hl hm
    have hg : 0 ≤ scale m := by unfold scale; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg] at he
    exact inverse_bound (by positivity : 0 < (m : ℝ)^2) ht.1 hc ht.2.1 ht.2.2.1 hl he
  refine ⟨both.mono fun _ h => h.1, isBigO_iff.mpr ⟨8*c, ?_⟩⟩
  filter_upwards [both] with m hm
  simpa only [Real.norm_eq_abs, abs_one, mul_one] using hm.2

theorem fractional_iff_bounded : Fractional ↔ BoundedRemainder := by
  refine ⟨fun h => (positive_and_bounded h).2, ?_⟩
  intro h
  obtain ⟨c,hc,bound⟩ := isBigO_iff'.mp h
  apply isBigO_iff.mpr
  refine ⟨2*c, ?_⟩
  filter_upwards [bound, log_bounds, T_atTop.eventually (eventually_ge_atTop (2*c)),
    eventually_gt_atTop 0] with m he ht hl hm
  rw [Real.norm_eq_abs, norm_one, mul_one] at he
  have hg : 0 ≤ scale m := by unfold scale; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg]
  exact quotient_bound (by positivity : 0 < (m : ℝ)^2) ht.1 hc ht.2.1 hl he

theorem two_term_iff_bounded : TwoTerm ↔ BoundedRemainder :=
  fractional_iff_two_term.symm.trans fractional_iff_bounded

end
end MultiplicationBudget.SecondTerm
