import ProgramSelection

/-! The pointwise assertion needs no invertible derivative. -/
namespace MF25.OrdinaryGauge.AnalyticProgram
open StructureCompetition Physical45 Physical45.Weights Marks45 Polynomial
open Set Filter Topology
open scoped Polynomial ContDiff
noncomputable section
set_option maxRecDepth 5600
set_option maxHeartbeats 1250000


open IsolatedGaps

theorem monic_centered_realization (y : Center) {τ : ℝ} (ht : τ ≠ 0)
    {p : ℝ[X]} (hd : p.natDegree ≤ 44) (hh : p.coeff 44 = 1) (hl : p.coeff 43 = 0)
    {x : Marks45.Chart} (hs : Strict x)
    (he : model (y.tableAt τ) x = active y.a y.b y.c τ p) :
    p.natDegree = 44 ∧ ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ p ∈ R := by
  have hp : coordinates 45 p 44 = 1 := hh
  have hz : coordinates 45 p 43 = 0 := hl
  have eq : reduced (coordinates 45 p) = p := by
    rw [reduced,translation,hp,hz,make_inv (Nat.lt_succ_of_le hd)]
    simp
  have hf : Fitted y τ (coordinates 45 p) x := ⟨hs,by rw [eq,he]⟩
  have ok := ordinary_program ht (show coordinates 45 p 44 ≠ 0 by rw [hp];exact one_ne_zero) hf
  rwa [make_inv (Nat.lt_succ_of_le hd)] at ok

#print axioms monic_centered_realization
end
end MF25.OrdinaryGauge.AnalyticProgram
