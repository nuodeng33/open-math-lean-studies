module

public import StructureCompetition.Intrinsic.Partition

/-! A single compact set contains the inverse images for all bounded perturbation parameters. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace TurningCubic
open RealProjection SemiGeometry Metric Presentations

def out (a x : ℝ) := x^3 - a*x

theorem bounded {A B a x : ℝ} (ha : |a| ≤ A) (hx : |out a x| ≤ B) :
    |x| ≤ A+B+2 := by
  have hA := (abs_nonneg _).trans ha
  have hB := (abs_nonneg _).trans hx
  have upper : |x|^3 ≤ B + A*|x| := by
    have h := abs_add_le (out a x) (a*x)
    rw [out,sub_add_cancel,abs_pow,abs_mul] at h
    exact h.trans (add_le_add hx (mul_le_mul_of_nonneg_right ha (abs_nonneg _)))
  by_contra! h
  have h1 : 1 < |x| := by linarith
  have h2 : A+B < |x|^2 := by nlinarith
  have lt := mul_lt_mul_of_pos_right h2 (show 0 < |x| by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h1.le hB]

theorem uniform_compact (A : ℝ) {K : Set ℝ} (hk : IsCompact K) :
    ∃ T : Set ℝ, IsCompact T ∧ ∀ a : ℝ, |a| ≤ A → out a ⁻¹' K ⊆ T := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (continuous_id (X := ℝ)).continuousOn
  refine ⟨closedBall 0 (A+B+2),isCompact_closedBall _ _,fun a ha x hx => ?_⟩
  have h : ‖out a x‖ ≤ B := hB _ hx
  rw [Real.norm_eq_abs] at h
  rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  exact bounded ha h

theorem proper (a : ℝ) : IsProperMap (out a) := by
  have hc : Continuous (out a) := (continuous_id.pow 3).sub (continuous_const.mul continuous_id)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,fun K hk => ?_⟩
  obtain ⟨T,hT,sub⟩ := uniform_compact |a| hk
  exact hT.of_isClosed_subset (hk.isClosed.preimage hc) (sub a le_rfl)

theorem polynomial : IsPoly (fun p : ℝ × ℝ => out p.1 p.2) :=
  (PMap.snd.scalar.pow 3).sub (PMap.fst.scalar.mul PMap.snd.scalar)

end TurningCubic

end
end StructureCompetition.Intrinsic
