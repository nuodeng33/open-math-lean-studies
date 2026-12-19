module

public import Interpolate
public import Population

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {B t : ℝ}

def tail (B : ℝ) (y : E) := if B < ‖y‖ then ‖y‖ ^ 2 / ((2 : ℕ) : ℝ) else 0

theorem tail_measurable (B : ℝ) : Measurable (tail (E := E) B) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (by fun_prop) measurable_const

theorem tail_bounded (B : ℝ) (y : E) : ‖tail B y‖ ≤ ‖y‖ ^ 2 / 2 := by
  rw [Real.norm_eq_abs,tail]
  split
  · rw [abs_of_nonneg (by positivity)]
    norm_num
  simp; positivity

theorem tail_integrable (hμ : Moment μ) (B : ℝ) : Integrable (tail B) μ :=
  (Integrable.div_const hμ 2).mono' (tail_measurable B).aestronglyMeasurable
    (Eventually.of_forall (tail_bounded B))

theorem tail_cutoff (hμ : Moment μ) (ht : 0 < t) :
    ∃ B : ℝ, 1 ≤ B ∧ (∫ y, tail B y ∂μ) ≤ t := by
  have h : Tendsto (fun k : ℕ => ∫ y, tail k y ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun k : ℕ => tail (E := E) k) (f := fun _ => (0:ℝ)) (μ := μ)
      (fun y => ‖y‖ ^ 2 / 2) (fun k => (tail_measurable _).aestronglyMeasurable)
      (Integrable.div_const hμ 2) (fun k => Eventually.of_forall (tail_bounded _))
    simp only [integral_zero] at h
    apply h
    filter_upwards with y
    obtain ⟨N,hN⟩ := exists_nat_gt ‖y‖
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with k hk
    have hnk : (N:ℝ) ≤ k := by exact_mod_cast hk
    exact (if_neg (not_lt.mpr (hN.le.trans hnk))).symm
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 1).and (h.eventually (gt_mem_nhds ht))).exists
  exact ⟨k,by exact_mod_cast hk,hk'.le⟩

theorem discretize (D : Finset E) (r : ℝ) :
    ∃ f : E → E, Measurable f ∧ (range f).Finite ∧
      ∀ y, (∃ x ∈ D, dist y x < r) → dist y (f y) < r := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,measurable_const,finite_range_const,by simp⟩
  | @insert x D _ ih =>
    obtain ⟨f,hf,hfin,h⟩ := ih
    let g := fun y => if dist y x < r then x else f y
    refine ⟨g,Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const hf, (hfin.insert x).subset ?_, ?_⟩
    · rintro _ ⟨y,rfl⟩
      by_cases h : dist y x < r <;> simp [g,h]
    rintro y ⟨z,hz,hy⟩
    by_cases hx : dist y x < r
    · simpa [g,hx] using hx
    simp only [g, if_neg hx]
    refine h y ⟨z,?_,hy⟩
    exact (Finset.mem_insert.mp hz).resolve_left fun e => hx (e ▸ hy)

structure Rounded (μ : Measure E) (t : ℝ) where
  B : ℝ
  cutoff : 1 ≤ B
  omitted : (∫ y, tail B y ∂μ) ≤ t / 2
  R : E → E
  meas : Measurable R
  finite : (range R).Finite
  discard : ∀ y, B < ‖y‖ → R y = 0
  close : ∀ y, ‖y‖ ≤ B → dist y (R y) ≤ t / (2 * (B + 1))

theorem rounded_exists [FiniteDimensional ℝ E] (hμ : Moment μ) (ht : 0 < t) :
    Nonempty (Rounded μ t) := by
  classical
  obtain ⟨B,hB,hc⟩ := tail_cutoff hμ (half_pos ht)
  have hb : 0 < B := by linarith
  let r := t / (2 * (B + 1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨D,_,hd,hnet⟩ := (isCompact_closedBall (0:E) B).finite_cover_balls hr
  obtain ⟨f,hf,hfin,h⟩ := discretize hd.toFinset r
  refine ⟨B,hB,hc,(fun y => if B < ‖y‖ then 0 else f y),
    Measurable.ite (measurableSet_lt measurable_const measurable_norm) measurable_const hf,
    (hfin.insert 0).subset ?_,fun y hy => if_pos hy, ?_⟩
  · rintro _ ⟨y,rfl⟩
    by_cases h : B < ‖y‖ <;> simp [h]
  intro y hy
  simp only [if_neg (not_lt.mpr hy)]
  obtain ⟨x,hx,hd'⟩ := mem_iUnion₂.mp (hnet (show y ∈ Metric.closedBall (0:E) B by simpa using hy))
  exact (h y ⟨x,hd.mem_toFinset.mpr hx,hd'⟩).le
end Dictionary
