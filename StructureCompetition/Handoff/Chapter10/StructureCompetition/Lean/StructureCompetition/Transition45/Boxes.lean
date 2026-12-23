module

public import StructureCompetition.Transition45.Targets
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The normalized 39 coordinates and nested compact boxes from NIL-PHYSICAL-44, equation (2). -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

abbrev Shape := Fin 4 → ℝ
abbrev Rest := Fin 34 → ℝ
abbrev Normal := Shape × ℝ × Rest
abbrev Slots := Fin 39 → ℝ
abbrev Ordinary := Fin 45 → ℝ

def centralShape : Shape := fun i =>
  if i.val = 0 then -1 else if i.val = 1 then 1 else if i.val = 2 then 0 else -1

def cube (r : ℝ) := Metric.closedBall centralShape r

def box (r η L : ℝ) : Set Normal :=
  cube r ×ˢ Icc η L ×ˢ Metric.closedBall (0 : Rest) L

theorem dimensions : Module.finrank ℝ Normal = 39 ∧ Module.finrank ℝ Slots = 39 ∧
    Module.finrank ℝ Ordinary = 45 := by
  simp only [Normal,Shape,Rest,Slots,Ordinary,Module.finrank_prod,Module.finrank_self,
    Module.finrank_pi,Fintype.card_fin]
  decide

theorem compact_box (r η L : ℝ) : IsCompact (box r η L) :=
  (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))

theorem nesting {a b : ℝ} (h : a < b) (η L : ℝ) :
    cube a ⊆ interior (cube b) ∧ box a η L ⊆ box b η L :=
  ⟨(Metric.closedBall_subset_ball h).trans Metric.ball_subset_interior_closedBall,
    prod_mono (Metric.closedBall_subset_closedBall h.le) (Subset.refl _)⟩

theorem in_box {x : Normal} {r η L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) :
    x ∈ box r η L ↔ (∀ i, |x.1 i-centralShape i| ≤ r) ∧
      (η ≤ x.2.1 ∧ x.2.1 ≤ L) ∧ (∀ j, |x.2.2 j| ≤ L) := by
  simp only [box,cube,mem_prod,mem_Icc,Metric.mem_closedBall,dist_pi_le_iff hr,
    dist_pi_le_iff hL,Real.dist_eq,Pi.zero_apply,sub_zero]

theorem strictly_inside {x : Normal} {r η L : ℝ}
    (hx : dist x.1 centralShape < r) (he : η < x.2.1) (hl : x.2.1 < L) (ht : ‖x.2.2‖ < L) :
    x ∈ interior (box r η L) := by
  rw [box,interior_prod_eq,interior_prod_eq,interior_Icc]
  refine ⟨Metric.ball_subset_interior_closedBall hx,⟨he,hl⟩,?_⟩
  exact Metric.ball_subset_interior_closedBall (by rw [Metric.mem_ball,dist_zero_right];exact ht)

end
end StructureCompetition.Transition45
