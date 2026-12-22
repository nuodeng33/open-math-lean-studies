module

public import MatrixCertificates.Degree32CubicChecks0
public import MatrixCertificates.Degree32CubicChecks1
public import MatrixCertificates.Degree32CubicChecks2
public import MatrixCertificates.Degree32CubicChecks3

@[expose] public section

namespace MultiplicationBudget.Cubic32.Cert
open Polynomial MatrixCertificates.Dyadic
set_option maxRecDepth 24000

private theorem center_eq (i : Fin 33) : chart (cp box) i = fc i := by
  simp only [chart,centerList,List.getElem?_ofFn,i.isLt,dite_eq_left,Option.getD_some]

private theorem columns (j : Fin 33) : (chartList (inputJet box)).map (fun a=>a.slope j) =
    List.ofFn (fun k : Fin 33 => ji k j) := by
  fin_cases j
  · exact column0
  · exact column1
  · exact column2
  · exact column3
  · exact column4
  · exact column5
  · exact column6
  · exact column7
  · exact column8
  · exact column9
  · exact column10
  · exact column11
  · exact column12
  · exact column13
  · exact column14
  · exact column15
  · exact column16
  · exact column17
  · exact column18
  · exact column19
  · exact column20
  · exact column21
  · exact column22
  · exact column23
  · exact column24
  · exact column25
  · exact column26
  · exact column27
  · exact column28
  · exact column29
  · exact column30
  · exact column31
  · exact column32

private theorem jac_eq (i : Fin 33) : (chart (inputJet box) i).slope = ji i := by
  funext j
  have h := congrArg (fun l : List I=>l[i.val]?.getD 0) (columns j)
  simp only [List.getElem?_map,List.getElem?_ofFn,i.isLt,dite_eq_left,Option.getD_some] at h
  unfold chart
  cases hx : (chartList (inputJet box))[i.val]? <;> simpa [hx] using! h

private theorem slope_bound (i : Fin 33) : rowBound (errI (fun k j=>I.point (r k j)) ji i) ≤ lb := by
  fin_cases i
  · exact slope0
  · exact slope1
  · exact slope2
  · exact slope3
  · exact slope4
  · exact slope5
  · exact slope6
  · exact slope7
  · exact slope8
  · exact slope9
  · exact slope10
  · exact slope11
  · exact slope12
  · exact slope13
  · exact slope14
  · exact slope15
  · exact slope16
  · exact slope17
  · exact slope18
  · exact slope19
  · exact slope20
  · exact slope21
  · exact slope22
  · exact slope23
  · exact slope24
  · exact slope25
  · exact slope26
  · exact slope27
  · exact slope28
  · exact slope29
  · exact slope30
  · exact slope31
  · exact slope32

private theorem residual_bound (i : Fin 33) : (dotI (fun j=>I.point (r i j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by
  fin_cases i
  · exact residual0
  · exact residual1
  · exact residual2
  · exact residual3
  · exact residual4
  · exact residual5
  · exact residual6
  · exact residual7
  · exact residual8
  · exact residual9
  · exact residual10
  · exact residual11
  · exact residual12
  · exact residual13
  · exact residual14
  · exact residual15
  · exact residual16
  · exact residual17
  · exact residual18
  · exact residual19
  · exact residual20
  · exact residual21
  · exact residual22
  · exact residual23
  · exact residual24
  · exact residual25
  · exact residual26
  · exact residual27
  · exact residual28
  · exact residual29
  · exact residual30
  · exact residual31
  · exact residual32

private theorem row_bound (i : Fin 33) : rowBound (fun j=>I.point (r i j)) ≤ rb := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32

theorem sparse_cube (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (near : ∀ i : Fin 33, |(targetPoly κ).coeff i.val - p.coeff i.val| ≤ scaled eta) :
    Computes (inputs ℝ) 6 p :=
  covers_of_bounds box κ eta eb rb lb r fc ji
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    center_eq jac_eq slope_bound residual_bound row_bound p hd near

end MultiplicationBudget.Cubic32.Cert

namespace MultiplicationBudget
open Polynomial

/-- All 33 coefficients may vary independently in a closed cube of radius
2⁻²⁶ around this sparse polynomial of degree 32. Six products suffice. -/
theorem six_products_near_cubic (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (near : ∀ i : Fin 33,
      |(X^32 + C (-(788978928213 : ℝ)/70368744177664)*X^3 : ℝ[X]).coeff i.val - p.coeff i.val|
        ≤ (1:ℝ)/2^26) : Computes (inputs ℝ) 6 p := by
  apply Cubic32.Cert.sparse_cube p hd
  have hk : Cubic32.scaled Cubic32.Cert.κ = -(788978928213 : ℝ)/70368744177664 := by
    norm_num [Cubic32.scaled,Cubic32.Cert.κ,MatrixCertificates.Dyadic.scale]
  have he : Cubic32.scaled Cubic32.Cert.eta = (1:ℝ)/2^26 := by
    norm_num [Cubic32.scaled,Cubic32.Cert.eta,MatrixCertificates.Dyadic.scale]
  simpa only [Cubic32.targetPoly,hk,he] using near

end MultiplicationBudget

#print axioms MultiplicationBudget.six_products_near_cubic
