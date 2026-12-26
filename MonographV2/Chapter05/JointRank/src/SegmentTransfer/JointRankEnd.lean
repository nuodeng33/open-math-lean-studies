import SegmentTransfer.JointRank
import BudgetAsymptotics.Main

/-!
# Reindexing & Final `Wired m` Constructor for `SEGMENT-TRANSFER`

Converts a `CircuitData m i spec α β η` with `Full .eps (coefficients (R m i) cdata.poly)`
and `R m i = degree m` into `BudgetAsymptotics.Segment.Wired m` via `Regular.reindex`.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer

open Polynomial
open MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateCore
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateVerify

noncomputable section

/-- Convert a `CircuitData` whose output polynomial has full derivative rank at `eps`
and satisfies `R m i = degree m` into `Segment.Wired m`. -/
theorem wired_of_circuitData_full {m : ℕ} {i : Fin 8} {spec : TemplateSpec} {α β η : ℝ}
    (cdata : CircuitData m i spec α β η)
    (hR : R m i = Segment.degree m)
    (hfull : Full (ParamIdx.eps : ParamIdx m i spec) (coefficients (R m i) cdata.poly)) :
    Segment.Wired m := by
  have hcenter : coords (coefficients (R m i) cdata.poly) 0 = 0 := by
    funext j
    change MvPolynomial.eval 0 (cdata.poly.coeff j.val) = 0
    have hcoeff : MvPolynomial.eval (0 : Point (ParamIdx m i spec)) (cdata.poly.coeff j.val) =
        (baseVal cdata.poly).coeff j.val := by
      rw [coeff_baseVal]
    rw [hcoeff, cdata.poly_base, coeff_zero]
  have hreg : Regular (R m i) cdata.gates (ParamIdx.eps : ParamIdx m i spec) cdata.poly :=
    { run := cdata.run
      bounded := cdata.poly_deg
      center := hcenter
      derivative := hfull }
  have hreg' : Regular (Segment.degree m) cdata.gates (ParamIdx.eps : ParamIdx m i spec) cdata.poly := by
    rwa [← hR]
  let eqv := Fintype.equivFin (ParamIdx m i spec)
  exact ⟨Fintype.card (ParamIdx m i spec), cdata.gates, eqv ParamIdx.eps,
    cdata.poly.map (MvPolynomial.rename eqv).toRingHom, cdata.gates_le,
    Regular.reindex eqv hreg'⟩

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
