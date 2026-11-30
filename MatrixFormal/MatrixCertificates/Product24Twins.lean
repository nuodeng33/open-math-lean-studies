import MatrixCertificates.MultiplicationRank32Model
import Mathlib.Analysis.Complex.Basic

/-! Two explicit normalized product24 programs over the same real target.
The two middle factors in the second program are complex conjugates. -/
namespace MultiplicationBudget.Product24Twins
open Rank32
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def splitWeights {K : Type*} [Field K] : Fin 35 → K := ![0,0,-12,(-5/2),12,(-7/2),2,2,(-71/2),156,(-7/2),7,610,(-1309/16),(15/4),-5,614,(-1341/16),(15/4),0,180,(5/4),-7,-2447,(1333/4),-15,-4,2,1,-143,(1361/8),(-3/2),-2,0,1]

def conjugateWeights {K : Type*} [Field K] (i : K) : Fin 35 → K := ![0,0,-12,(-5/2),12,(-7/2),2,2,(-71/2),156,(-7/2),(1 + (-6) * i),(612 + (-4) * i),((-1325/16) + (1) * i),(15/4),(1 + (6) * i),(612 + (4) * i),((-1325/16) + (-1) * i),(15/4),0,180,(5/4),-7,-2807,(1323/4),-17,-4,2,1,-143,(1361/8),(-3/2),-2,0,1]

private def octic {K : Type*} [Field K] (x : K) :=
  x^8 - 6*x^6 + 10*x^4 + 12*x^3 + 36*x^2
private def twelfth {K : Type*} [Field K] (x : K) :=
  x^12 - 4*x^10 + 2*x^9 - 3*x^8 - x^5 - 2*x^4 - 2*x^3 + x^2 + x - 2
private def firstHalf {K : Type*} [Field K] (x : K) := x^4-2*x^2+6*x
private def secondHalf {K : Type*} [Field K] (x : K) := x^4-4*x^2-6*x

def target {K : Type*} [Field K] (x : K) : K :=
  octic x * ((twelfth x)^2 - (firstHalf x)^2 + (2*x^4+x^2-3*x))
    - 2*twelfth x + 2*octic x - 3*x^4 + x^2 + 3*x - 2

theorem split_target {K : Type*} [Field K] [CharZero K] (x : K) :
    wire .product24 splitWeights x = target x := by
  dsimp [wire,splitWeights,target,twelfth,firstHalf,octic]
  ring

theorem conjugate_target {K : Type*} [Field K] [CharZero K] (i x : K) (hi : i^2 = -1) :
    wire .product24 (conjugateWeights i) x = target x := by
  have h : wire .product24 (conjugateWeights i) x +
      (i^2+1)*octic x*(secondHalf x)^2 = target x := by
    dsimp [wire,conjugateWeights,target,twelfth,firstHalf,secondHalf,octic]
    ring
  simpa [hi] using h

/-- The real parameter vector computes this target, as does the displayed nonreal one. -/
theorem common_target (x : ℂ) :
    wire .product24 splitWeights x = wire .product24 (conjugateWeights Complex.I) x :=
  (split_target x).trans (conjugate_target Complex.I x Complex.I_sq).symm

theorem nonreal_operand : ((conjugateWeights Complex.I) 11).im = -6 := by
  change ((1:ℂ) + (-6:ℂ)*Complex.I).im = -6
  norm_num [Complex.add_im,Complex.mul_im]

#print axioms common_target
#print axioms nonreal_operand
end MultiplicationBudget.Product24Twins
