module

public import StructureCompetition.Marks45.Prefix

/-!
# The thirteen affine coordinates of a reciprocal position

NIL-SECANT-44-CHECK.md §1. The order is x, y, d, K₁, E₁, K₂, E₂,
φ₃, φ₂, φ₁, φ₀, φ_U, φ_{U²}. We use M = C/2, so the three quadratic
terms of V are x N², N M and v M².
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def shortN (t U : ℝ[X]) (d : Thirteen) :=
  C (d 1)*t+C (d 3)*U+C (d 5)*U^2

def shortM (t U : ℝ[X]) (d : Thirteen) :=
  C (1/2:ℝ)*(C (d 2)*t+C (d 4)*U+C (d 6)*U^2)

def N (t U : ℝ[X]) (w : Eleven) (d : Thirteen) :=
  H t U w + shortN t U d

def M (t U : ℝ[X]) (w : Eleven) (d : Thirteen) :=
  T t U w + shortM t U d

def readout (t U : ℝ[X]) (w : Eleven) (d : Thirteen) :=
  C (d 7)*T t U w+C (d 8)*H t U w+C (d 9)*t+C (d 10)+C (d 11)*U+C (d 12)*U^2

def value (x v : ℝ) (n m : ℝ[X]) := C x*n^2+n*m+C v*m^2

def V (t U : ℝ[X]) (z : Chart) (v : ℝ) :=
  let d := interpolate z v
  value (d 0) v (N t U z.1 d) (M t U z.1 d)+readout t U z.1 d

theorem N_line (t U : ℝ[X]) (z : Chart) (v : ℝ) :
    N t U z.1 (interpolate z v) = N t U z.1 z.2.1+C v*shortN t U z.2.2.1 := by
  simp only [interpolate,N,shortN,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
  ring

theorem M_line (t U : ℝ[X]) (z : Chart) (v : ℝ) :
    M t U z.1 (interpolate z v) = M t U z.1 z.2.1+C v*shortM t U z.2.2.1 := by
  simp only [interpolate,M,shortM,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
  ring

theorem readout_line (t U : ℝ[X]) (z : Chart) (v : ℝ) :
    readout t U z.1 (interpolate z v) =
      readout t U z.1 z.2.1+C v*readout t U z.1 z.2.2.1 := by
  simp only [interpolate,readout,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
  ring

end
end StructureCompetition.Marks45
