module

public import Refinements.Estimates
public import MatrixCertificates.Degree32CubicResult
public import Refinements.Sparse0
public import Refinements.Sparse1
public import Refinements.Sparse2
public import Refinements.Sparse3

/-!
# Reproduce the original sparse cubic quantitative certificate
The certificate data, including the actual parameter box, are imported
from the degree-32 circuit. Only the bounds are sharpened here.
-/
@[expose] public section

namespace MultiplicationBudget.Cubic32.Cert.Sharp
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32 MultiplicationBudget.SharpCube Polynomial
set_option maxRecDepth 48000
set_option maxHeartbeats 1200000

def data : Data where
  d := box
  target := targetRaw κ
  r := r
  fc := fc
  ji := ji
  eta := eta
  error := 2136
  op := 228908110928064975364982995
  lip := 580226194220600339741156
  move := 6731077574324244995

theorem certificate : Valid data := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    centerList, ?_, ?_, ⟨23,by decide +kernel⟩⟩
  · intro j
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
    ‖lin (R data) (F data 0 - base data)‖ ≤ 2136 / (2:ℝ)^80 := by
  simpa only [scaled,data,scale,Int.cast_pow,Int.cast_ofNat] using err_bound certificate

theorem norm_exact :
    ‖(lin (R data)).toContinuousLinearMap‖ = 228908110928064975364982995 / (2:ℝ)^80 := by
  simpa only [scaled,data,scale,Int.cast_pow,Int.cast_ofNat] using exact_norm certificate

theorem strict_contraction (y x z : V 33) (hx : x ∈ domain box) (hz : z ∈ domain box) :
    dist (update data y x) (update data y z) ≤ 580226194220600339741156 / (2:ℝ)^80 * dist x z := by
  simpa only [scaled,data,scale,Int.cast_pow,Int.cast_ofNat] using contraction certificate y x z hx hz

theorem movement (y x : V 33) (hy : ∀ i, |base data i-y i| ≤ scaled eta)
    (hx : x ∈ domain box) :
    ‖update data y x‖ ≤ 6731077574324244995 / (2:ℝ)^80 := by
  simpa only [scaled,data,scale,Int.cast_pow,Int.cast_ofNat] using displacement certificate y x hy hx

theorem paper_bounds :
    580226194220600339741156 / (2:ℝ)^80 < 48/100 ∧
    228908110928064975364982995 / (2:ℝ)^80 < 190 ∧
    6731077574324244995 / (2:ℝ)^80 < 3/524288 := by norm_num

theorem sharp_cover (p : ℝ[X]) (hd : p.natDegree ≤ 32)
    (h : ∀ i : Fin 33, |(X^32 + C (-(788978928213 : ℝ)/70368744177664)*X^3 : ℝ[X]).coeff i.val -
      p.coeff i.val| ≤ (1:ℝ)/2^26) :
    Computes (inputs ℝ) 6 p := by
  apply covers certificate p hd
  have hk : scaled κ = -(788978928213 : ℝ)/70368744177664 := by norm_num [scaled,κ,scale]
  have he : scaled eta = (1:ℝ)/2^26 := by norm_num [scaled,eta,scale]
  change ∀ i : Fin 33, |scaled (targetRaw κ i) - p.coeff i.val| ≤ scaled eta
  simpa only [← Cubic32.target_coeff,targetPoly,hk,he] using h

end MultiplicationBudget.Cubic32.Cert.Sharp
