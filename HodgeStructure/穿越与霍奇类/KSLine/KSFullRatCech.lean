import KSFullRatHermitian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace KSGram
open KSFull KSClifford KSTorus Complex
open scoped Matrix ContDiff
noncomputable section
variable {P : M32} {Z : KSFull.Mat}

def exponent (P : M32) (Z : KSFull.Mat) (a : Lattice) (x : P.Space) : ℂ :=
  helix P (overR Z) x (deck P a) / 2 +
  helix P (overR Z) (deck P a) (deck P a) / 4 +
  ((cup Z a a:ℂ)/2)

def omega2 : ℂ := 2 * Real.pi * Complex.I

def factor (P : M32) (Z : KSFull.Mat) (a : Lattice) (x : P.Space) :=
  Complex.exp (exponent P Z a x * omega2)

theorem exponentZero (P : M32) (Z : KSFull.Mat) (x : P.Space) : exponent P Z 0 x = 0 := by
  have k : P.home.symm 0 = 0 := map_zero P.realModel.symm
  simp [exponent,helix,k,read₂,cup]

theorem exponentDelta (h : atPoint P (overR Z)) (a b : Lattice) (x : P.Space) :
    exponent P Z a (x + deck P b) + exponent P Z b x =
      exponent P Z (a+b) x - (cup Z a b:ℂ) := by
  have k := helixSwap h (deck P b) (deck P a)
  have p (m : Lattice) : P.home.symm (deck P m) = lattice m := P.home.symm_apply_apply _
  rw [p,p,cupPair h.1] at k
  push_cast at k
  simp only [exponent,map_add,helixRight,helixAdd,cupExpand,Int.cast_add]
  linear_combination k / 4

theorem alternatingDelta (h : atPoint P (overR Z)) (a b : Lattice) (x : P.Space) :
    exponent P Z b (x + deck P a) + exponent P Z a x -
      (exponent P Z a (x+deck P b) + exponent P Z b x) =
      read₂ (overR Z) (lattice a) (lattice b) := by
  rw [exponentDelta h,exponentDelta h,add_comm b a,cupPair h.1]
  push_cast
  ring

theorem factorZero (P : M32) (Z : KSFull.Mat) (x : P.Space) : factor P Z 0 x = 1 := by
  rw [factor,exponentZero,zero_mul,exp_zero]

theorem factorNonzero (P : M32) (Z : KSFull.Mat) (a : Lattice) (x : P.Space) :
    factor P Z a x ≠ 0 := exp_ne_zero _

theorem factorLaw (h : atPoint P (overR Z)) (a b : Lattice) (x : P.Space) :
    factor P Z a (x+deck P b) * factor P Z b x = factor P Z (b+a) x := by
  rw [factor,factor,factor,←exp_add,←add_mul,exponentDelta h,sub_mul,exp_sub,
     add_comm b a,omega2,Complex.exp_int_mul_two_pi_mul_I,div_one]

theorem exponentAnalytic (P : M32) (Z : KSFull.Mat) (a : Lattice) :
    ContDiff ℂ ω (exponent P Z a) :=
  (((helixAnalytic P _ _).div_const _).add contDiff_const).add contDiff_const

theorem factorAnalytic (P : M32) (Z : KSFull.Mat) (a : Lattice) :
    ContDiff ℂ ω (factor P Z a) := by
  exact ((exponentAnalytic P Z a).mul contDiff_const).cexp

end
end KSGram
