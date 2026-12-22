module

public import MatrixCertificates.Taylor32Checks0
public import MatrixCertificates.Taylor32Checks1
public import MatrixCertificates.Taylor32Checks2
public import MatrixCertificates.Taylor32Checks3

@[expose] public section

namespace MultiplicationBudget.Taylor32
open Polynomial MatrixCertificates.Dyadic Cubic32
set_option maxRecDepth 24000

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
  cases hx : (chartList (inputJet box))[i.val]? <;> simpa [hx] using! h


theorem covers (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (near : ∀ i : Fin 33, |scaled (target i) - p.coeff i.val| ≤ scaled eta) :
    Computes (inputs ℝ) 6 p :=
  covers_raw_of_bounds box target eta eb rb lb r fc ji
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      center_eq jac_eq (fun i=>(checked i).2.1)
      (fun i=>(checked i).2.2.1) (fun i=>(checked i).2.2.2) p hd near

end MultiplicationBudget.Taylor32
