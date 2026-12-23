module

public import StructureCompetition.Marks45.Cubic

/-!
# Polynomial extension across coincident reciprocal positions

NIL-PHYSICAL-44.md §1, NIL-SECANT-44-CHECK.md §1. Reduction by
v² − σv + π uses no division. The remainder is G + v (F + a_G G).
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def G (t U : ℝ[X]) (z : Chart) :=
  P₀ t U z-C z.2.2.2.2*P₂ t U z-C (z.2.2.2.1*z.2.2.2.2)*P₃ t U z

def F (t U : ℝ[X]) (z : Chart) :=
  P₁ t U z+C z.2.2.2.1*P₂ t U z+C (z.2.2.2.1^2-z.2.2.2.2)*P₃ t U z-
    C (z.1 8)*G t U z

def freePart (t U : ℝ[X]) (w : Eleven) :=
  C (w 9)*T t U w+C (w 10)*H t U w

def output (t U : ℝ[X]) (z : Chart) :=
  F t U z * G t U z + freePart t U z.1

theorem reduce_cubic (t U : ℝ[X]) (z : Chart) (v : ℝ) :
    V t U z v = G t U z + C v * (F t U z + C (z.1 8)*G t U z) +
      C (v^2-z.2.2.2.1*v+z.2.2.2.2)*(P₂ t U z+C (v+z.2.2.2.1)*P₃ t U z) := by
  rw [expansion,F,sub_add_cancel,G]
  simp only [map_add,map_sub,map_pow,map_mul]
  ring

theorem at_position (t U : ℝ[X]) {z : Chart} {v : ℝ} (hv : root z v) :
    V t U z v = G t U z + C v * (F t U z + C (z.1 8)*G t U z) := by
  rw [reduce_cubic,hv,map_zero,zero_mul,add_zero]

end
end StructureCompetition.Marks45
