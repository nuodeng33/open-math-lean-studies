module

public import StructureCompetition.PencilSelection.TestHole

/-!
# The same relative radius in any ball

SEVEN-COMPETITION.md §1. A translation and nonzero rescaling
preserve the space of tests and preserve nonvanishing at some point.
The uniform bound applies after either change of coordinates.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {f : E → ℝ}

def AvoidsTest (f : E → ℝ) (b : ℝ) :=
  ∀ (a : E) (t : ℝ), 0 < t →
    ∃ x, dist x a < t/2 ∧ ∀ y, dist y x < t*b → f y ≠ 0

theorem unzoom (a y : E) {t : ℝ} (ht : 0 < t) : a+t • (t⁻¹ • (y-a)) = y := by
  rw [smul_inv_smul₀ ht.ne',add_sub_cancel]

theorem rescaled_hole (h : f ∈ testSpace E d) (hn : f ≠ 0) {b : ℝ}
    (hu : ∀ q ∈ testSpace E d, q ≠ 0 → TestHole q b) : AvoidsTest f b := by
  intro a t ht
  have he : (fun x => f (a+t • x)) ≠ 0 := by
    intro hz
    apply hn
    ext y
    exact (congrArg f (unzoom a y ht).symm).trans (congrFun hz _)
  obtain ⟨u,hh,hx⟩ := hu _ (test_rescale h a t) he
  refine ⟨a+t • u,?_,?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_lt_mul_of_pos_left hh ht).trans_eq (by ring)
  intro y hy
  let v := t⁻¹ • (y-a)
  have heq : a+t • v = y := unzoom a y ht
  have hd : dist (a+t • v) (a+t • u) < t*b := heq.symm ▸ hy
  rw [dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht] at hd
  exact heq ▸ hx v (Metric.mem_ball.mpr (lt_of_mul_lt_mul_left hd ht.le))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]
include μ

theorem radius_by_degree (d : ℕ) :
    ∃ b > (0:ℝ), b ≤ 1/2 ∧ ∀ f ∈ testSpace E d, f ≠ 0 → AvoidsTest f b := by
  obtain ⟨b,hb,he,hh⟩ := test_holes μ d
  exact ⟨b,hb,he,fun _ hf hn => rescaled_hole hf hn hh⟩

end
end StructureCompetition.PencilSelection
