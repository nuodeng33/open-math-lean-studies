module

public import StructureCompetition.SevenMarks.Family

/-! SEVEN-MARK-MAX §3. The normalized old readout moves with the prefix. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable (d : Data) (u : Source)

set_option maxHeartbeats 1800000 in
theorem moving_old {v : Source → Six} (hv : ∀ i, AnalyticAt ℝ (fun z => v z i) u) :
    Family u (fun z => oldValue (moving d z) (v z)) := by
  unfold oldValue BasisData.octic BasisData.twelve
  repeat' first
    | apply Family.add
    | exact Family.constant _ _
    | apply Family.mul
    | apply Family.scalar
    | exact hv _
  all_goals
    simp only [moving,perturb,Prefix.table]
    apply ContDiffAt.analyticAt
    fun_prop

theorem moving_rows {v : Source → Six} (hv : ∀ i, AnalyticAt ℝ (fun z => v z i) u) :
    Family u (fun z => (moving d z).rows (readRows (v z))) := by
  unfold Prefix.rows Prefix.low readRows
  repeat' first
    | exact moving_upper d u
    | exact moving_lower d u
    | apply Family.add
    | exact Family.constant _ _
    | apply Family.mul
    | apply Family.scalar
    | exact hv _

theorem moving_arm {v : Source → Four} (hv : ∀ i, AnalyticAt ℝ (fun z => v z i) u) :
    Family u (fun z => (moving d z).operand (readQuad (v z))) := by
  unfold Prefix.operand readQuad
  repeat' first
    | exact moving_upper d u
    | exact moving_lower d u
    | apply Family.add
    | exact Family.constant _ _
    | apply Family.mul
    | apply Family.scalar
    | exact hv _

theorem moving_frame {v : Source → Coords}
    (h1 : ∀ i, AnalyticAt ℝ (fun z => (v z).1 i) u)
    (h2 : ∀ i, AnalyticAt ℝ (fun z => (v z).2.1 i) u)
    (h3 : ∀ i, AnalyticAt ℝ (fun z => (v z).2.2 i) u) :
    Family u (fun z => frame (moving d z) (v z)) :=
  (((moving_top d u).mul (moving_arm d u h1)).add (moving_rows d u h2)).add (moving_old d u h3)

end
end StructureCompetition.SevenMarks
