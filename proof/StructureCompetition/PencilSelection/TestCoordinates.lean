module

public import StructureCompetition.PencilSelection.TestSpace

/-!
# Continuous evaluation in a fixed finite coefficient chart

SEVEN-COMPETITION.md §1. Choose coordinates in the space of polynomial
functions, so a nonzero vector always gives a nonzero function. The
coordinate sphere is compact independently of the particular polynomial.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory
attribute [local instance] test_finite

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev TestVector (d : ℕ) := Fin (finrank ℝ (testSpace E d)) → ℝ

def testIndex (d : ℕ) : TestVector E d ≃ₗ[ℝ] testSpace E d :=
  (finBasis ℝ (testSpace E d)).equivFun.symm

theorem test_eval_continuous (d : ℕ) :
    Continuous (fun p : TestVector E d × E => (testIndex E d p.1).val p.2) := by
  let B := finBasis ℝ (testSpace E d)
  have he (v : TestVector E d) (x : E) :
      (testIndex E d v).val x = ∑ i, v i*(B i).val x := by
    rw [testIndex,Basis.equivFun_symm_apply,Submodule.coe_sum,Finset.sum_apply]
    rfl
  simp_rw [he]
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact ((continuous_apply i).comp continuous_fst).mul
    ((polynomial_continuous (test_poly (B i).property)).comp continuous_snd)

variable {E} {d : ℕ} [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
include μ

theorem test_spot {f : E → ℝ} (h : f ∈ testSpace E d) (hn : f ≠ 0) :
    ∃ x : E, ‖x‖ < 1/2 ∧ f x ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra! hf
    exact hn (funext hf)
  have hd := Measure.dense_of_ae (polynomial_ae_ne μ (test_poly h) ha)
  obtain ⟨x,hx,he⟩ := ((mem_closure_iff_frequently.mp (hd 0)).and_eventually
    (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))).exists
  exact ⟨x,by simpa only [Metric.mem_ball,dist_zero_right] using he,hx⟩

theorem test_patch (w : TestVector E d) (hw : w ∈ Metric.sphere 0 1) :
    ∃ U ∈ 𝓝 w, ∃ r > (0:ℝ), ∃ x : E, ‖x‖ < 1/2 ∧
      ∀ v ∈ U, ∀ y ∈ Metric.ball x r, (testIndex E d v).val y ≠ 0 := by
  have hn : (testIndex E d w).val ≠ 0 := by
    intro hz
    have he := (testIndex E d).injective
      (show testIndex E d w = testIndex E d 0 by rw [map_zero];exact Subtype.ext hz)
    simp [he] at hw
  obtain ⟨x,hx,he⟩ := test_spot μ (testIndex E d w).property hn
  have hm : {p : TestVector E d × E | (testIndex E d p.1).val p.2 ≠ 0} ∈ 𝓝 (w,x) :=
    (isOpen_ne_fun (test_eval_continuous E d) continuous_const).mem_nhds he
  obtain ⟨U,hu,V,hv,hs⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hv
  exact ⟨U,hu,r,hr,x,hx,fun v h y hy => hs (show (v,y) ∈ U ×ˢ V from ⟨h,hh hy⟩)⟩

end
end StructureCompetition.PencilSelection
