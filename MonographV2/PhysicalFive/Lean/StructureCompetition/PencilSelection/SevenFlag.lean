module

public import StructureCompetition.PencilSelection.GateReadout

/-!
# Real independent targets of seven products lie on the ordinary chart

SEVEN-FLAG.md §1 and PAIR-OBSTRUCTION.md §6. Every history of a
realization can be cleaned without changing its output space. At an
independent target the computed filter gives the same seven labels.
This proves the full exact-target penalty criterion.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg} {p : ℝ[X]}

theorem independent_flag (h : Program initial 7 V) (hp : p ∈ V) (hd : p.natDegree = 44)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 45 => p.coeff i.val)) :
    GateHistory flagSeven V := by
  obtain ⟨l,hl,hk⟩ := recorded_history h
  exact hl.recognize gate_unique hk hp hd hi ▸ hl

theorem GateHistory.ordinary (h : GateHistory flagSeven V) (hp : p ∈ V)
    (hd : p.natDegree = 44) : OrdinaryOutput p := by
  cases h with
  | push prev hf hg ha hb _ _ _ =>
    obtain ⟨_,hw⟩ := prev.low
    exact hw.readout hf.mem hg.mem ⟨hf.monic,ha,hg.monic,hb⟩ hp hd

theorem independent_ordinary (h : Program initial 7 V) (hp : p ∈ V) (hd : p.natDegree = 44)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 45 => p.coeff i.val)) :
    OrdinaryOutput p :=
  (independent_flag h hp hd hi).ordinary hp hd

theorem independent_seven : IndependentSeven :=
  fun _ p h hp hd hi => ordinary_in_marked_closure ⟨p,independent_ordinary h hp hd hi,rfl⟩

theorem full_zero_iff_chart : fullError = 0 ↔ chartError = 0 :=
  ⟨independent_seven.transfer,fun h => le_antisymm (full_error_le_chart.trans_eq h) full_error_nonneg⟩

theorem full_penalty {R : RawPencil → Prop} (hr : ∀ Q, GuardedMarks Q → R Q) :
    fullError ≤ worstPrice R ∧ (fullError = 0 ↔ worstPrice R = 0) :=
  ⟨seven_le_penalty R,independent_seven.price_iff hr⟩

theorem full_residual_price :
    fullError ≤ worstPrice (fun Q => Q.P.h ≠ 0) ∧
      (fullError = 0 ↔ worstPrice (fun Q => Q.P.h ≠ 0) = 0) :=
  full_penalty (fun _ h => h.1)

theorem full_single_price :
    fullError ≤ worstPrice hasMark ∧ (fullError = 0 ↔ worstPrice hasMark = 0) :=
  ⟨seven_le_penalty _,full_zero_iff_chart.trans chart_single_price⟩

end
end StructureCompetition.PencilSelection
