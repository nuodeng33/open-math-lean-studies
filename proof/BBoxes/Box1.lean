module
public import BBoxes.Box1Rows00
public import BBoxes.Box1Rows03
public import BBoxes.Box1Rows06
public import BBoxes.Box1Rows09
public import BBoxes.Box1Rows12
public import BBoxes.Box1Rows15
public import BBoxes.Box1Rows18
public import BBoxes.Box1Rows21
public import BBoxes.Box1Rows24
public import BBoxes.Box1Rows27
public import BBoxes.Box1Rows30


/-! Dyadic box 1. Each of the 33 rows is checked independently in the kernel. -/
@[expose] public section
namespace MultiplicationBudget.BBoxes.Box1
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0


private theorem checked (i : Fin 33) : Cell i := by
  fin_cases i
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
  · exact cell5
  · exact cell6
  · exact cell7
  · exact cell8
  · exact cell9
  · exact cell10
  · exact cell11
  · exact cell12
  · exact cell13
  · exact cell14
  · exact cell15
  · exact cell16
  · exact cell17
  · exact cell18
  · exact cell19
  · exact cell20
  · exact cell21
  · exact cell22
  · exact cell23
  · exact cell24
  · exact cell25
  · exact cell26
  · exact cell27
  · exact cell28
  · exact cell29
  · exact cell30
  · exact cell31
  · exact cell32
private theorem center_eq (i : Fin 33) : chart (cp box) i = fc i := by
  simp only [chart,centerList,List.getElem?_ofFn,i.isLt,dite_eq_left,Option.getD_some]

private theorem jac_eq (i : Fin 33) : (chart (inputJet box) i).slope = ji i := by
  funext j
  have h := congrArg (fun l : List I=>l[i.val]?.getD 0) (checked j).1
  simp only [List.getElem?_map,List.getElem?_ofFn,i.isLt,dite_eq_left,Option.getD_some] at h
  unfold chart
  cases hx : (chartList (inputJet box))[i.val]? <;> simp [hx] at h <;> exact h

theorem reaches : Reaches theta := by
  intro y near
  rw [← box_eq]
  exact roots box target eta eb rb lb r fc ji
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      center_eq jac_eq (fun i=>(checked i).2.1)
      (fun i=>(checked i).2.2.1) (fun i=>(checked i).2.2.2) y near

end MultiplicationBudget.BBoxes.Box1
