module

public import StructureCompetition.PencilSelection.ScaledHole

/-!
# From the error of a cone to a subfamily outside a polynomial cut

SEVEN-COMPETITION.md §1. A ball about a unit target and disjoint from
the subfamily contains a smaller ball missing the entire cone. The
center of this smaller ball has norm at most two.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : Set E} {f : E → ℝ} {b e : ℝ}

def ConeFit (A : Set E) (e : ℝ) : Prop :=
  0 ≤ e ∧ A.Nonempty ∧
    (∀ x ∈ A, ∀ a : ℝ, a ≠ 0 → a • x ∈ A) ∧
    ∀ x, ‖x‖ = 1 → Metric.infDist x A ≤ e

theorem ConeFit.rescale (h : ConeFit A e) (x : E) (hx : x ≠ 0) :
    Metric.infDist x A ≤ ‖x‖*e := by
  have hp := norm_pos_iff.mpr hx
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hp.ne']
  apply (div_le_iff₀' hp).mp
  refine le_trans ((Metric.le_infDist h.2.1).mpr ?_) (h.2.2.2 _ hn)
  intro y hy
  have he := Metric.infDist_le_dist_of_mem (x := x) (h.2.2.1 _ hy ‖x‖ hp.ne')
  apply (div_le_iff₀' hp).mpr
  rw [← Real.norm_of_nonneg hp.le,← dist_smul₀]
  simpa only [Real.norm_of_nonneg hp.le,smul_inv_smul₀ hp.ne'] using he

omit [NormedSpace ℝ E] in
theorem AvoidsTest.gap (h : AvoidsTest f b) (hb : b ≤ 1/2)
    (hc : ∀ y ∈ A \ B, f y = 0) {v : E} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hv : ‖v‖ = 1) (hd : t = Metric.infDist v B) :
    ∃ x : E, x ≠ 0 ∧ ‖x‖ ≤ 2 ∧ ∀ y ∈ A, t*b ≤ dist x y := by
  obtain ⟨x,hx,he⟩ := h v t ht
  have hx₀ : x ≠ 0 := by
    intro hz
    rw [hz,dist_zero_left,hv] at hx
    linarith
  have hs := dist_triangle x v 0
  rw [dist_zero_right,dist_zero_right,hv] at hs
  refine ⟨x,hx₀,by linarith,?_⟩
  intro y hy
  by_contra! hlt
  apply he y (by rwa [dist_comm])
  refine hc y ⟨hy,fun hm => ?_⟩
  have hl := hd.trans_le (Metric.infDist_le_dist_of_mem hm)
  have hu := dist_triangle v x y
  rw [dist_comm v x] at hu
  have hh := mul_le_mul_of_nonneg_left hb ht.le
  linarith

theorem ConeFit.compare (ha : ConeFit A e) (h : AvoidsTest f b) (hb : 0 < b) (hu : b ≤ 1/2)
    (hc : ∀ y ∈ A \ B, f y = 0) {v : E} (hv : ‖v‖ = 1)
    (ht : Metric.infDist v B ≤ 1) : Metric.infDist v B ≤ (2/b)*e := by
  have he := ha.1
  rcases le_or_gt (Metric.infDist v B) 0 with hn|hn
  · exact hn.trans (by positivity)
  obtain ⟨x,hx,hs,hh⟩ := h.gap hu hc hn ht hv rfl
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  exact ((Metric.le_infDist ha.2.1).mpr (fun y hy => hh _ hy)).trans
    ((ha.rescale _ hx).trans (mul_le_mul_of_nonneg_right hs he))

end
end StructureCompetition.PencilSelection
