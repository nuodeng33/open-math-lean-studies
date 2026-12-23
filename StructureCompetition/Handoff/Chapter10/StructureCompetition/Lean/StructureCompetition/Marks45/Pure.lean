module

public import StructureCompetition.Marks45.Nil

/-!
# The four pure shape entries at the nilpotent table

NIL-PHYSICAL-44.md §3. The terms subtracted from the intercept
are polynomial expressions in the common data and the slopes.
The degree-three and degree-two corrections use the x intercept.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def offset4 (z : Chart) :=
  z.2.1 1-z.2.2.2.2*(2*((1/2)*z.2.2.1 2))

def offset3 (z : Chart) (x : ℝ) :=
  2*x*z.2.1 1+(1/2)*z.2.1 2-z.2.2.2.2*(2*z.2.2.1 0*z.2.2.1 1)

def offset2 (z : Chart) (x : ℝ) :=
  let y := z.2.1 1
  let d := (1/2)*z.2.1 2
  let r := z.2.2.1 0
  let s := z.2.2.1 1
  let e := (1/2)*z.2.2.1 2
  x*y^2+y*d-z.2.2.2.2*(2*r*y*s+x*s^2+s*e+2*d*e)-
    z.2.2.2.1*z.2.2.2.2*(r*s^2+e^2)

def pure4 (z : Chart) := z.2.1 0+offset4 z
def pure3 (z : Chart) := z.2.1 7+offset3 z (z.2.1 0)
def pure2 (z : Chart) := z.2.1 8+offset2 z (z.2.1 0)

theorem pure4_eq (z : Chart) :
    pure4 z = z.2.1 0+z.2.1 1-z.2.2.2.2*z.2.2.1 2 := by
  unfold pure4 offset4
  ring

theorem pure_formula (z : Chart) :
    G X 0 z = X^5+C (pure4 z)*X^4+C (pure3 z)*X^3+C (pure2 z)*X^2+
      C (z.2.1 9)*X+C (z.2.1 10) := by
  simp only [G,P₀,P₂,P₃,N,M,shortN,shortM,H,T,readout,pure4,pure3,pure2,
    offset4,offset3,offset2,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_mul,mul_zero,add_zero,map_mul,map_pow,map_add,map_sub,map_ofNat]
  ring

end
end StructureCompetition.Marks45
