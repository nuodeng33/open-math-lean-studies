module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A reusable geometric null-set lemma, not tied to any training model.
The forbidden direction is excluded by a CLOSED difference constraint.
Pairwise separation without a closed constraint would not pass to closure. -/
noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal
namespace MAIS.Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem on_closure {S R : Set E} (hc : IsClosed R)
    (h : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ R) :
    ∀ x ∈ closure S, ∀ y ∈ closure S, x - y ∈ R := by
  intro x hx y hy
  have hy' (a : E) (ha : a ∈ S) : a - y ∈ R :=
    closure_minimal (t := (fun b => a - b) ⁻¹' R) (fun b hb => h a ha b hb)
      (hc.preimage (continuous_const.sub continuous_id)) hy
  exact closure_minimal (t := (fun a => a - y) ⁻¹' R) hy'
    (hc.preimage (continuous_id.sub continuous_const)) hx

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Countably many distinct translates within a fixed bounded set replace
a coordinate splitting and Fubini. No measurability assumption on S. -/
theorem null_of_closed_forbidden {S R : Set E} {z : E} {r : ℝ}
    (hb : S ⊆ closedBall z r) (hc : IsClosed R)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ R)
    (v : E) (hv : ∀ t : ℝ, t ≠ 0 → t • v ∉ R) : μ S = 0 := by
  letI := FiniteDimensional.proper ℝ E
  let t (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ht (n : ℕ) : |t n| ≤ 1 := by
    unfold t
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hinj : Function.Injective t := by
    intro i j he
    have h : (i : ℝ) + 1 = (j : ℝ) + 1 := inv_injective he
    exact_mod_cast add_right_cancel h
  let A (n : ℕ) := (fun x => t n • v + x) ⁻¹' closure S
  have hm (n : ℕ) : MeasurableSet (A n) :=
    (isClosed_closure.preimage (continuous_const.add continuous_id)).measurableSet
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hix hjx
    have h := on_closure hc hd (t i • v + x) hix (t j • v + x) hjx
    rw [add_sub_add_right_eq_sub, ← sub_smul] at h
    exact hv _ (sub_ne_zero.mpr (hinj.ne hij)) h
  have bound : (⋃ n, A n) ⊆ closedBall z (‖v‖ + r) := by
    rintro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    have h : dist (t n • v + x) z ≤ r :=
      closure_minimal hb isClosed_closedBall hn
    exact (dist_triangle x (t n • v + x) z).trans (add_le_add
      (by rw [dist_comm, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (ht n)) h)
  have hfin := lt_of_le_of_lt (measure_mono (μ := μ) bound) measure_closedBall_lt_top
  have he : μ (closure S) = 0 := by
    by_contra hne
    rw [measure_iUnion disj hm] at hfin
    simp only [A, measure_preimage_add] at hfin
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hfin
    exact lt_irrefl _ hfin
  exact measure_mono_null subset_closure he

#print axioms null_of_closed_forbidden
end MAIS.Cone
