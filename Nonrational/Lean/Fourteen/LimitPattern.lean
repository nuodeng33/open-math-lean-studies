module

public import Fourteen.LimitEval
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact model and its rational perturbations

At the endpoint the exceptional entry is zero. Throughout the half-open interval
below it, that entry is strictly positive and every original positive entry is at
least one. All other zeros persist.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter Topology

namespace Fourteen.LimitFamily

def endpoint : ℝ := 8 + 4 * Real.sqrt 5

lemma endpoint_gt : 16 < endpoint := by
  have h : 2 < Real.sqrt 5 := by
    nlinarith only [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  unfold endpoint
  linarith only [h]

lemma endpoint_eq : 16 + 16 * endpoint - endpoint ^ 2 = 0 := by
  unfold endpoint
  nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private lemma rat_quad (u : ℚ) (z : Quad) : ∃ r : ℚ, (r : ℝ) = quad u z := by
  refine ⟨z.1 + (z.2.1 * u + z.2.2 * u ^ 2), ?_⟩
  simp only [quad, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast]

private lemma rat_quart (u : ℚ) (z : Quart) : ∃ r : ℚ, (r : ℝ) = quart u z := by
  refine ⟨z.1 + (z.2.1 * u + z.2.2.1 * u ^ 2 + z.2.2.2.1 * u ^ 3 +
    z.2.2.2.2 * u ^ 4), ?_⟩
  simp only [quart, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast]

lemma parameters : ∃ q : ℕ → ℚ, (∀ n, 0 ≤ (q n : ℝ) ∧ (q n : ℝ) < endpoint) ∧
    Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 endpoint) := by
  have ex (n : ℕ) : ∃ r : ℚ, endpoint - 1 / (n + 1 : ℝ) < r ∧ (r : ℝ) < endpoint :=
    exists_rat_btwn (sub_lt_self _ (by positivity))
  choose q hq hq' using ex
  refine ⟨q, fun n ↦ ⟨?_, hq' n⟩, ?_⟩
  · have h : 1 / (n + 1 : ℝ) ≤ 1 := by
      simpa only [div_one] using one_div_le_one_div_of_le
        (show (0 : ℝ) < 1 from zero_lt_one)
        (show 1 ≤ (n : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg n))
    linarith only [endpoint_gt, hq n, h]
  · have ha : Tendsto (fun _ : ℕ ↦ endpoint) atTop (𝓝 endpoint) := tendsto_const_nhds
    have hb := ha.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hb ha
      (fun n ↦ (hq n).le) (fun n ↦ (hq' n).le)

namespace Table

variable {m n : ℕ} {d : Table m n}

lemma slack_zero (hd : d.Verified) : d.slack endpoint d.row d.col = 0 := by
  rw [exceptional hd, endpoint_eq, mul_zero]

lemma slack_pos (hd : d.Verified) {u : ℝ} (hu : 0 ≤ u) (hu' : u < endpoint) :
    0 < d.slack u d.row d.col := by
  have he : 16 + 16 * u - u ^ 2 = (endpoint - u) * (endpoint + u - 16) := by
    linarith only [endpoint_eq]
  rw [exceptional hd, he]
  exact mul_pos (weight_pos hd hu) (mul_pos (sub_pos.mpr hu') (by linarith only [endpoint_gt, hu]))

/-- All unchanged entries, with a uniform lower bound on the positive ones. -/
def fixedEntries (d : Table m n) (p : Fin n → Vec) (v : Fin m → Vec) : Prop :=
  ∀ (f : Fin m) (i : Fin n), ¬ (f = d.row ∧ i = d.col) →
    if d.mask f i then asForm (v f) (p i) = 0 else 1 ≤ asForm (v f) (p i)

theorem interval (hd : d.Verified) {u : ℝ} (hu : 0 ≤ u) (hu' : u < endpoint) :
    d.fixedEntries (d.point u) (d.normal u) ∧ 0 < d.slack u d.row d.col :=
  ⟨regular hd hu, slack_pos hd hu hu'⟩

def matchesTable (d : Table m n) (p : Fin n → Vec) (v : Fin m → Vec) : Prop :=
  ∀ f i, if d.mask f i then asForm (v f) (p i) = 0 else 0 < asForm (v f) (p i)

theorem limit_pattern (hd : d.Verified) :
    d.matchesTable (d.point endpoint) (d.normal endpoint) := by
  intro f i
  change if d.mask f i then d.slack endpoint f i = 0 else 0 < d.slack endpoint f i
  by_cases hfi : f = d.row ∧ i = d.col
  · obtain ⟨rfl, rfl⟩ := hfi
    rw [ite_eq_left hd.2.1]
    exact slack_zero hd
  · have h := regular hd (u := endpoint) (by linarith only [endpoint_gt]) f i hfi
    split <;> rename_i hf
    · rw [ite_eq_left hf] at h
      exact h
    · rw [ite_eq_right hf] at h
      exact zero_lt_one.trans_le h

variable (d : Table m n)

lemma rational (u : ℚ) :
    (∀ i k, ∃ r : ℚ, (r : ℝ) = d.point u i k) ∧ ∀ f k, ∃ r : ℚ, (r : ℝ) = d.normal u f k :=
  ⟨fun i k ↦ rat_quad u (d.points i k), fun f k ↦ rat_quart u (d.forms f k)⟩

lemma continuous_point : Continuous d.point := by
  refine continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
  simp only [point, quad]
  fun_prop

lemma continuous_normal : Continuous d.normal := by
  refine continuous_pi fun f ↦ continuous_pi fun k ↦ ?_
  simp only [normal, quart]
  fun_prop

lemma continuous_slack (f : Fin m) (i : Fin n) : Continuous (fun u ↦ d.slack u f i) := by
  simp only [eval, sext]
  fun_prop

/-- Joint convergence of both rational factors. Only the designated entry is
positive at finite stages and zero in the limit among the prescribed zeros. -/
theorem approximants (hd : d.Verified) :
    ∃ (p : ℕ → Fin n → Vec) (v : ℕ → Fin m → Vec)
      (p₀ : Fin n → Vec) (v₀ : Fin m → Vec),
      (∀ j, (∀ i k, ∃ r : ℚ, (r : ℝ) = p j i k) ∧
        (∀ f k, ∃ r : ℚ, (r : ℝ) = v j f k) ∧
        d.fixedEntries (p j) (v j) ∧ 0 < asForm (v j d.row) (p j d.col)) ∧
      Tendsto p atTop (𝓝 p₀) ∧ Tendsto v atTop (𝓝 v₀) ∧
      Tendsto (fun j ↦ asForm (v j d.row) (p j d.col)) atTop (𝓝 0) ∧
      d.matchesTable p₀ v₀ := by
  obtain ⟨q, hq, ht⟩ := parameters
  refine ⟨fun j ↦ d.point (q j), fun j ↦ d.normal (q j), d.point endpoint, d.normal endpoint,
    fun j ↦ ⟨(d.rational (q j)).1, (d.rational (q j)).2, interval hd (hq j).1 (hq j).2⟩,
    (d.continuous_point.tendsto endpoint).comp ht, (d.continuous_normal.tendsto endpoint).comp ht,
    ?_, limit_pattern hd⟩
  have h := ((d.continuous_slack d.row d.col).tendsto endpoint).comp ht
  rw [slack_zero hd] at h
  exact h

end Table
end Fourteen.LimitFamily
