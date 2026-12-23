module

public import StructureCompetition.Marks45.Coordinates

/-!
# Shared octic and twelfth-degree polynomials in the physical chart

QUARTIC-DIRECTIONS-44.md §1. The order of the shared entries is
k, h, j, n, i, v_low, g, ℓ, a_G, r_T, s_H. The two table arguments are
ordinary polynomials. No truncation of powers of U takes place.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def H (t U : ℝ[X]) (w : Eleven) :=
  t^2 + C (w 0)*U*t + C (w 3)*U^2*t + C (w 6)*U^3

def T (t U : ℝ[X]) (w : Eleven) :=
  t^3 + U*(C (w 1)*t^2 + C (w 2)*t) + U^2*(C (w 4)*t^2 + C (w 5)*t) +
    U^3*(C (w 6 + w 3*w 1 + w 0*w 4 - 2*w 0*w 3)*t + C (w 7))

def shiftU (w : Eleven) := w 1 - w 0
def shiftSq (w : Eleven) := w 4 - w 3

def pivot (w : Eleven) :=
  w 6-w 3*shiftU w-w 0*shiftSq w+2*shiftU w*shiftSq w

def J (t U : ℝ[X]) (w : Eleven) :=
  t+C (shiftU w)*U+C (shiftSq w)*U^2

abbrev third (t U : ℝ[X]) (w : Eleven) : Reg := augment early (H t U w)
abbrev fourth (t U : ℝ[X]) (w : Eleven) : Reg := augment (third t U w) (T t U w)

def interpolate (z : Chart) (v : ℝ) : Thirteen := z.2.1 + v • z.2.2.1
def discriminant (z : Chart) : ℝ := z.2.2.2.1^2 - 4*z.2.2.2.2
def root (z : Chart) (v : ℝ) := v^2-z.2.2.2.1*v+z.2.2.2.2 = 0
def armGuard (z : Chart) (v : ℝ) := 0 < 1-4*v*(interpolate z v 0)

structure Strict (z : Chart) : Prop where
  distinct : 0 < discriminant z
  split : ∀ v, root z v → armGuard z v
  fourth : pivot z.1 ≠ 0

end
end StructureCompetition.Marks45
