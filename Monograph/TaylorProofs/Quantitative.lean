module

public import TaylorProofs.Derivative
public import MatrixCertificates.Taylor32Cost
import all MatrixCertificates.Taylor32Cube

/-! Sharp Taylor certificate for the actual centered real coefficient map. -/
@[expose] public section
namespace MultiplicationBudget.Taylor32.Paper
open Polynomial Filter Topology MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
open scoped Matrix
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000
open MultiplicationBudget.SharpCube

def data : Data where
  d := box
  target := target
  r := r
  fc := fc
  ji := ji
  eta := eta
  error := eb
  op := rb
  lip := lb
  move := 10178

theorem certificate : Valid data := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    centerList, fun j => (Taylor32.checked j).1, fun i => (Taylor32.checked i).2,
    ⟨23,by decide +kernel⟩⟩

theorem radius_exact : scaled box.radius = (1:ℝ)/2^42 := by
  norm_num [scaled,scale,box]

theorem residual :
    ‖lin (R data) (F data 0 - base data)‖ ≤ 3474 / (2:ℝ)^80 := by
  simpa only [scaled,data,eb,scale,Int.cast_pow,Int.cast_ofNat] using err_bound certificate

theorem norm_exact :
    ‖(lin (R data)).toContinuousLinearMap‖ = 190567282795231309306265600 / (2:ℝ)^80 := by
  simpa only [scaled,data,rb,scale,Int.cast_pow,Int.cast_ofNat] using exact_norm certificate

theorem derivative (x : V 33) (hx : x ∈ domain box) :
    ‖ContinuousLinearMap.id ℝ (V 33) -
      (lin (R data)).toContinuousLinearMap.comp (fderiv ℝ (F data) x)‖ ≤
        28787868873310678 / (2:ℝ)^80 := by
  simpa only [scaled,data,lb,scale,Int.cast_pow,Int.cast_ofNat] using derivative_bound certificate hx

theorem strict_contraction (y x z : V 33) (hx : x ∈ domain box) (hz : z ∈ domain box) :
    dist (update data y x) (update data y z) ≤ 28787868873310678 / (2:ℝ)^80 * dist x z := by
  simpa only [scaled,data,lb,scale,Int.cast_pow,Int.cast_ofNat] using contraction certificate y x z hx hz

theorem movement (y x : V 33) (hy : ∀ i, |base data i-y i| ≤ (1:ℝ)/2^80)
    (hx : x ∈ domain box) :
    ‖update data y x‖ ≤ 10178 / (2:ℝ)^80 := by
  have he : (1:ℝ)/2^80 = scaled data.eta := by norm_num [scaled,data,eta,scale]
  rw [he] at hy
  simpa only [scaled,data,scale,Int.cast_pow,Int.cast_ofNat] using displacement certificate y x hy hx

theorem paper_bounds :
    28787868873310678 / (2:ℝ)^80 < 1 ∧
    10178 / (2:ℝ)^80 < 1/(2:ℝ)^42 := by norm_num

theorem invertible : Function.Bijective (lin (R data)) :=
  ⟨preconditioner_injective certificate,LinearMap.surjective_of_injective
    (preconditioner_injective certificate)⟩

end MultiplicationBudget.Taylor32.Paper
