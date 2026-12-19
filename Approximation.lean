module

public import Quantize

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {t : ℝ}

namespace Rounded
variable (P : Rounded μ t)

def discrete (lam : ℝ) (U : Dict E m) :=
  ∫ y, loss lam (P.R y) U ∂μ

theorem tau_le_one (l : ℕ) : tau l ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem rounded_size (ht : t ≤ 1) (y : E) : ‖P.R y‖ ≤ P.B + 1 := by
  have hB := P.cutoff
  rcases le_or_gt ‖y‖ P.B with hy|hy
  · have h := (le_div_iff₀ (by linarith : 0 < 2 * (P.B + 1))).mp (P.close y hy)
    have hr : dist y (P.R y) ≤ 1 := by nlinarith [dist_nonneg (x:=y) (y:=P.R y)]
    have hx := dist_triangle (P.R y) y 0
    simp only [dist_zero_right] at hx
    rw [dist_comm] at hx
    linarith
  rw [P.discard y hy, norm_zero]
  linarith

theorem diff (hl : 0 < lam) (ht : 0 < t) (ht' : t ≤ 1) (U : Dict E m) (y : E) :
    |loss lam (P.R y) U - loss lam y U| ≤ tail P.B y + t/2 := by
  have hB := P.cutoff
  unfold tail
  split
  · next h =>
      rw [P.discard y h]
      have hz : loss lam (0:E) U = 0 := le_antisymm
        ((loss_le_zero hl).trans_eq (by simp)) (loss_nonneg hl)
      rw [hz,zero_sub,abs_neg,abs_of_nonneg (loss_nonneg hl)]
      exact (loss_le_zero hl).trans (le_add_of_nonneg_right (half_pos ht).le)
  next h =>
    have hy := not_lt.mp h
    refine (loss_lipschitz hl).trans ?_
    have hx := (le_div_iff₀ (by linarith : 0 < 2 * (P.B + 1))).mp (P.close y hy)
    calc
      _ ≤ (P.B + 1) * ‖P.R y - y‖ :=
        mul_le_mul_of_nonneg_right (max_le (P.rounded_size ht' y) (by linarith)) (norm_nonneg _)
      _ ≤ _ := by rw [←dist_eq_norm,dist_comm]; linarith

variable [IsProbabilityMeasure μ]

theorem discrete_formula (lam : ℝ) (U : Dict E m) :
    P.discrete lam U = ∑ x ∈ P.finite.toFinset, μ.real {y | P.R y = x} * loss lam x U := by
  classical
  let D := P.finite.toFinset
  let f := fun (x y : E) => Set.indicator {z | P.R z = x} (fun _ => loss lam x U) y
  have hm (x : E) : MeasurableSet {y | P.R y = x} := P.meas (measurableSet_singleton x)
  have he (y : E) : loss lam (P.R y) U = ∑ x ∈ D, f x y := by
    rw [Finset.sum_eq_single_of_mem (P.R y) (P.finite.mem_toFinset.mpr (mem_range_self y))]
    · simp [f]
    intro x _ h
    simp [f, Ne.symm h]
  unfold discrete
  simp_rw [he]
  have hi (x : E) (_ : x ∈ D) : Integrable (f x) μ := (integrable_const _).indicator (hm x)
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun x _ =>
    (integral_indicator_const (loss lam x U) (hm x)).trans (smul_eq_mul _ _)

theorem integrable_discrete (hl : 0 < lam) (ht : t ≤ 1) (U : Dict E m) :
    Integrable (fun y => loss lam (P.R y) U) μ := by
  refine (integrable_const ((P.B + 1)^2/2)).mono'
    ((loss_datum U hl).measurable.comp P.meas).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (loss_nonneg hl)]
  exact (loss_le_zero hl).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (P.rounded_size ht y) 2) (by norm_num))

theorem uniform (hμ : Moment μ) (hl : 0 < lam) (ht : 0 < t) (ht' : t ≤ 1)
    (U : Dict E m) : |P.discrete lam U - objective lam μ U| ≤ t := by
  unfold discrete objective
  rw [← integral_sub (P.integrable_discrete hl ht' U) (integrable_loss hl hμ U),← Real.norm_eq_abs]
  have hi : Integrable (fun y => tail P.B y + t/2) μ :=
    (tail_integrable hμ _).add (integrable_const _)
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact P.diff hl ht ht' U y
  rw [integral_add (tail_integrable hμ _) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [P.omitted]

theorem near (hl : 0 < lam) (ht : 0 < t) (ht' : t ≤ 1) {W : Dict E m}
    (hd : dist U W ≤ mesh lam P.B t) :
    P.discrete lam W ≤ P.discrete lam U + t := by
  have hi : Integrable (fun y => loss lam (P.R y) U + t) μ :=
    (P.integrable_discrete hl ht' U).add (integrable_const _)
  refine (integral_mono (P.integrable_discrete hl ht' W) hi (fun y =>
    mesh_bound hl P.cutoff ht (P.rounded_size ht' y) hd)).trans_eq ?_
  rw [integral_add (P.integrable_discrete hl ht' U) (integrable_const _)]
  simp [discrete]

end Rounded
end Dictionary
