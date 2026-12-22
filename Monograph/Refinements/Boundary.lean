module

public import Refinements.Estimates
public import MatrixCertificates.Degree31BoundaryCube
public import Refinements.Boundary0
public import Refinements.Boundary1
public import Refinements.Boundary2
public import Refinements.Boundary3

/-!
# Reproduce the original degree-31 boundary quantitative certificate
The certificate data, including the actual parameter box, are imported
from the degree-32 circuit. Only the bounds are sharpened here.
-/
@[expose] public section

namespace MultiplicationBudget.Boundary31.Sharp
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32 MultiplicationBudget.SharpCube Polynomial
set_option maxRecDepth 48000
set_option maxHeartbeats 1200000

def data : Data where
  d := box
  target := target
  r := r
  fc := fc
  ji := ji
  eta := eta
  error := 117354
  op := 13073965564867713784225784289
  lip := 564658619451106653598995
  move := 114875362513244308

theorem certificate : Valid data := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    centerList, ?_, ?_, ⟨9,by decide +kernel⟩⟩
  · intro j
    fin_cases j
    · exact cell0.1
    · exact cell1.1
    · exact cell2.1
    · exact cell3.1
    · exact cell4.1
    · exact cell5.1
    · exact cell6.1
    · exact cell7.1
    · exact cell8.1
    · exact cell9.1
    · exact cell10.1
    · exact cell11.1
    · exact cell12.1
    · exact cell13.1
    · exact cell14.1
    · exact cell15.1
    · exact cell16.1
    · exact cell17.1
    · exact cell18.1
    · exact cell19.1
    · exact cell20.1
    · exact cell21.1
    · exact cell22.1
    · exact cell23.1
    · exact cell24.1
    · exact cell25.1
    · exact cell26.1
    · exact cell27.1
    · exact cell28.1
    · exact cell29.1
    · exact cell30.1
    · exact cell31.1
    · exact cell32.1
  · intro i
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

theorem residual :
    ‖lin (R data) (F data 0 - base data)‖ ≤ 117354 / (2:ℝ)^80 := by
  simpa only [scaled,data,scale,Int.cast_pow,Int.cast_ofNat] using err_bound certificate

theorem norm_exact :
    ‖(lin (R data)).toContinuousLinearMap‖ = 13073965564867713784225784289 / (2:ℝ)^80 := by
  simpa only [scaled,data,scale,Int.cast_pow,Int.cast_ofNat] using exact_norm certificate

theorem strict_contraction (y x z : V 33) (hx : x ∈ domain box) (hz : z ∈ domain box) :
    dist (update data y x) (update data y z) ≤ 564658619451106653598995 / (2:ℝ)^80 * dist x z := by
  simpa only [scaled,data,scale,Int.cast_pow,Int.cast_ofNat] using contraction certificate y x z hx hz

theorem movement (y x : V 33) (hy : ∀ i, |base data i-y i| ≤ scaled eta)
    (hx : x ∈ domain box) :
    ‖update data y x‖ ≤ 114875362513244308 / (2:ℝ)^80 := by
  simpa only [scaled,data,scale,Int.cast_pow,Int.cast_ofNat] using displacement certificate y x hy hx

theorem paper_bounds :
    564658619451106653598995 / (2:ℝ)^80 < 1/2 ∧
    13073965564867713784225784289 / (2:ℝ)^80 < 10815 ∧
    114875362513244308 / (2:ℝ)^80 < 1/(2:ℝ)^23 := by norm_num

theorem sharp_cover (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (h : ∀ i : Fin 33, |(X^32 + X^31 : ℝ[X]).coeff i.val -
      p.coeff i.val| ≤ (1:ℝ)/2^38) :
    Computes (inputs ℝ) 6 p := by
  apply covers certificate p hd
  have he : scaled eta = (1:ℝ)/2^38 := by norm_num [scaled,eta,scale]
  change ∀ i : Fin 33, |scaled (target i) - p.coeff i.val| ≤ scaled eta
  simpa only [← Boundary31.target_coeff,he] using h

end MultiplicationBudget.Boundary31.Sharp
