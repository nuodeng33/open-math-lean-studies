module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.FunProp

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! PAIR-CHARTS. Subsequence and reciprocal coordinates on the real projective line. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set
noncomputable section

def Escapes (x : ℕ → ℝ) : Prop :=
  Tendsto (fun i => (x i)⁻¹) atTop (𝓝 0) ∧ ∀ᶠ i in atTop, x i ≠ 0

theorem finite_or_escape (x : ℕ → ℝ) :
    (∃ c : ℝ, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 c)) ∨ Escapes x := by
  by_cases h : ∃ b : ℝ, ∃ᶠ i in atTop, x i ∈ Metric.closedBall (0:ℝ) b
  · obtain ⟨b,hb⟩ := h
    obtain ⟨c,_,k,hk,hc⟩ := (isCompact_closedBall (0:ℝ) b).tendsto_subseq' hb
    exact .inl ⟨c,k,hk,hc⟩
  have hu : Tendsto (fun i => ‖x i‖) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    have he : ∀ᶠ i in atTop, x i ∉ Metric.closedBall (0:ℝ) b :=
      not_frequently.mp (fun e => h ⟨b,e⟩)
    filter_upwards [he] with i hi
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hi
    exact hi.le
  right
  refine ⟨tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hu),?_⟩
  filter_upwards [hu.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  exact norm_pos_iff.mp hi

lemma bounded_subsequence (x : ℕ → ℝ) (v : ℝ) (h : Tendsto (fun i => (x i)^2) atTop (𝓝 v)) :
     ∃ c : ℝ, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 c) := by
  have hm : ∀ᶠ i in atTop, x i ∈ Metric.closedBall (0:ℝ) (Real.sqrt v+1) := by
    filter_upwards [h.sqrt.eventually (gt_mem_nhds (show Real.sqrt v < Real.sqrt v+1 by linarith))]
      with i hi
    simp only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    rw [Real.sqrt_sq_eq_abs] at hi
    exact hi.le
  obtain ⟨c,_,k,hk,hc⟩ := (isCompact_closedBall (0:ℝ) _).tendsto_subseq' hm.frequently
  exact ⟨c,k,hk,hc⟩

lemma signed_zero {x : ℕ → ℝ} (h : Tendsto (fun i => (x i)^2) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, sub_zero, Real.norm_eq_abs] using h.sqrt

end
end MultiplicationBudget.PairC
