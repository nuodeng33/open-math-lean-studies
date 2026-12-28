module

public import StructureCompetition.Physical45.Regular
public import StructureCompetition.Physical45.Thick

/-! NIL-PHYSICAL-44. A list in the unextended nilpotent equations suffices. It must exhaust even roots whose regularity is unknown. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Transition45 Marks45 Topology Filter Set Metric
open scoped Polynomial
noncomputable section

structure OriginalList {m : ℕ} (a : ℝ) (w : Cubic) (z : Fin m → Chart) : Prop where
  complete : ∀ q : Chart, shape 0 q ∈ Transition45.cube a → 0 < discriminant q →
    model 0 q = nil w → ∃ i, z i = q
  solves : ∀ i, model 0 (z i) = nil w
  inside : ∀ i, dist (shape 0 (z i)) centralShape < a
  legal : ∀ i, Strict (z i)
  separate : Function.Injective fun i => shape 0 (z i)
  regular : ∀ i, Marks45.Regular (model 0) (z i)

variable {m : ℕ} {a : ℝ} {w : Cubic} {z : Fin m → Chart}

theorem OriginalList.seed (h : OriginalList a w z) (y : Center) :
    Seed a (y.physicalMap chart) (y.physicalShape chart) (guards chart)
      0 (nil w) (unchart ∘ z) := by
  have hz := fun i => (h.legal i).distinct
  refine ⟨fun _ => y.path_smooth.continuous.continuousAt,?_,?_,?_,
    fun i => unchart_pos (hz i),fun i => chart_guard (h.legal i),
    fun _ => y.pattern_smooth.continuous.continuousAt,?_,
    fun _ => y.path_smooth.contDiffAt.analyticAt,fun i => y.nil_regular (hz i) (h.regular i)⟩
  · intro x hx hp eq
    have h₁ := box_positive (positive_arrange hp)
    rw [y.nil_chart] at eq
    obtain ⟨i,hi⟩ := h.complete (chart x) (by rwa [chart_pure]) h₁ eq
    exact ⟨i,by rw [Function.comp_apply,hi,unchart_chart hp]⟩
  · intro i
    rw [y.nil_chart,Function.comp_apply,chart_unchart (hz i)]
    exact h.solves _
  · intro i
    rw [Function.comp_apply,unchart_shape (hz i)]
    exact h.inside i
  intro i j he
  simp only [chart_zero,Function.comp_apply] at he
  rw [unchart_shape (hz i),unchart_shape (hz j)] at he
  exact h.separate he

end
end StructureCompetition.Physical45
