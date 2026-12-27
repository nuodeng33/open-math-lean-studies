module

public import StructureCompetition.Marks45.Arms

/-!
# Exact cubic interpolation before reduction

NIL-SECANT-44-CHECK.md §1. All coefficients are real polynomials in X.
The position variable has not yet been restricted by either of the two guards.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def P₀ (t U : ℝ[X]) (z : Chart) :=
  let n := N t U z.1 z.2.1
  let m := M t U z.1 z.2.1
  C (z.2.1 0)*n^2+n*m+readout t U z.1 z.2.1

def P₁ (t U : ℝ[X]) (z : Chart) :=
  let n := N t U z.1 z.2.1
  let m := M t U z.1 z.2.1
  let u := shortN t U z.2.2.1
  let w := shortM t U z.2.2.1
  C (z.2.2.1 0)*n^2+2*C (z.2.1 0)*n*u+n*w+u*m+m^2+readout t U z.1 z.2.2.1

def P₂ (t U : ℝ[X]) (z : Chart) :=
  let n := N t U z.1 z.2.1
  let m := M t U z.1 z.2.1
  let u := shortN t U z.2.2.1
  let w := shortM t U z.2.2.1
  2*C (z.2.2.1 0)*n*u+C (z.2.1 0)*u^2+u*w+2*m*w

def P₃ (t U : ℝ[X]) (z : Chart) :=
  C (z.2.2.1 0)*(shortN t U z.2.2.1)^2+(shortM t U z.2.2.1)^2

theorem expansion (t U : ℝ[X]) (z : Chart) (v : ℝ) :
    V t U z v = P₀ t U z+C v*P₁ t U z+C v^2*P₂ t U z+C v^3*P₃ t U z := by
  simp only [V,N_line,M_line,readout_line,value,P₀,P₁,P₂,P₃]
  rw [show interpolate z v 0 = z.2.1 0 + v*z.2.2.1 0 from rfl,map_add,map_mul]
  ring

end
end StructureCompetition.Marks45
