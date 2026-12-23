module

public import StructureCompetition.Physical45.LastProduct

/-! NIL-PHYSICAL-44. A uniform comparison for ordinary coefficient distances under every bounded reverse shift. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Topology Set Metric
open scoped Polynomial
noncomputable section

namespace Center

variable (y : Center)

def shiftObserve (t : ℝ) : Factor →L[ℝ] Shape :=
  (y.proj4.comp ((taylor t).comp
    (build21.comp read21.toLinearEquiv.toLinearMap))).toContinuousLinearMap

lemma observe_shift {p : ℝ[X]} (hp : p.natDegree ≤ 20) (t : ℝ) :
    y.shiftObserve t (factor (taylor (-t) p)) = y.proj4 p := by
  have h : (taylor (-t) p).natDegree < 21 := (natDegree_taylor ..).trans_lt
    (hp.trans_lt (by decide))
  change y.proj4 (taylor t (make (read21 (read21.symm _)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,make_inv h,taylor_taylor,add_neg_cancel,taylor_zero]

lemma shiftObserve_continuous : Continuous y.shiftObserve := by
  apply continuous_clm_apply.mpr
  intro x
  let p := make (read21 x)
  have hd : p.natDegree < 45 := (make_height (read21 x)).trans_lt (by decide)
  change Continuous (fun t => y.proj4 (taylor t p))
  apply continuous_pi
  intro i
  let D := entry y.a y.b y.c (16-4*i.val)
  change Continuous (fun t => D (taylor t p))
  simp only [translation hd,map_add,map_smul,smul_eq_mul]
  exact continuous_const.add (continuous_id.mul
    (continuous_iff_continuousAt.mpr fun _ => continuous_inc D p continuousAt_id))

theorem uniform_shift (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ closedBall (0 : ℝ) B, ∀ p q : ℝ[X],
      p.natDegree ≤ 20 → q.natDegree ≤ 20 →
      dist (y.proj4 p) (y.proj4 q) ≤
        C*dist (factor (taylor (-t) p)) (factor (taylor (-t) q)) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℝ) B).exists_bound_of_continuousOn
    y.shiftObserve_continuous.continuousOn
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),?_⟩
  intro t ht p q hp hq
  rw [← y.observe_shift hp t,← y.observe_shift hq t,dist_eq_norm,←map_sub,dist_eq_norm]
  exact ((y.shiftObserve t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((hM t ht).trans (le_max_left ..)) (norm_nonneg _))

end Center

end
end StructureCompetition.Physical45
