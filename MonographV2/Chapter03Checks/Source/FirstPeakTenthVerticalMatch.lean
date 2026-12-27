import FirstPeakTenthVerticalProgram
import FirstPeakSixStrip

/-! Identification with the integer coefficients. Odd rows are read before evaluating the square-zero parameter at zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Source.Calc RatJet Direction
namespace Vertical
set_option maxHeartbeats 16200000
set_option maxRecDepth 65000
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _

theorem odd_as_integer (x : ℕ → K) (v : Expr) (p : Integer.IP)
    (a : closed (Integer.rat p)=true)
    (b : Expr.agrees 1 (num 162*v) (eps*Expr.lit (Integer.rat p))=true)
    (h : v.read (jets x)=0) : Integer.read x p=0 := by
  rw [←Integer.read_rat]
  apply odd_read x _ _ a b
  rw [Expr.read_mul,h,mul_zero]

theorem even_as_integer (x : ℕ → K) (v : Expr) (p : Integer.IP)
    (a : closed (Integer.rat p)=true)
    (b : Expr.agrees 1 (num 162*v) (Expr.lit (Integer.rat p))=true)
    (h : v.read (jets x)=0) : Integer.read x p=0 := by
  rw [←Integer.read_rat]
  apply even_read x _ _ a b
  rw [Expr.read_mul,h,mul_zero]

theorem integer0 (x : ℕ → K) (h : eq0.read (jets x)=0) :
    Integer.read x row0=0 :=
  odd_as_integer x eq0 row0 (by decide +kernel) (by decide +kernel) h

theorem integer1 (x : ℕ → K) (h : (slope 6).read (jets x)=0) :
    Integer.read x row1=0 :=
  even_as_integer x (slope 6) row1 (by decide +kernel) (by decide +kernel) h

theorem integer2 (x : ℕ → K) (h : (slope 5).read (jets x)=0) :
    Integer.read x row2=0 :=
  odd_as_integer x (slope 5) row2 (by decide +kernel) (by decide +kernel) h

theorem integer3 (x : ℕ → K) (h : (slope 3).read (jets x)=0) :
    Integer.read x row3=0 :=
  odd_as_integer x (slope 3) row3 (by decide +kernel) (by decide +kernel) h

theorem integer4 (x : ℕ → K) (h : (row 11-letter 3*hcol).read (jets x)=0) :
    Integer.read x row4=0 :=
  odd_as_integer x (row 11-letter 3*hcol) row4 (by decide +kernel) (by decide +kernel) h

theorem integer5 (x : ℕ → K) (h : (seven+letter 3*jcol).read (jets x)=0) :
    Integer.read x row5=0 :=
  odd_as_integer x (seven+letter 3*jcol) row5 (by decide +kernel) (by decide +kernel) h

theorem integer6 (x : ℕ → K) (h : (last 6).read (jets x)=0) :
    Integer.read x row6=0 :=
  even_as_integer x (last 6) row6 (by decide +kernel) (by decide +kernel) h

theorem integer7 (x : ℕ → K) (h : (last 5).read (jets x)=0) :
    Integer.read x row7=0 :=
  odd_as_integer x (last 5) row7 (by decide +kernel) (by decide +kernel) h

theorem integer8 (x : ℕ → K) (h : (last 3).read (jets x)=0) :
    Integer.read x row8=0 :=
  odd_as_integer x (last 3) row8 (by decide +kernel) (by decide +kernel) h

#print axioms integer0
#print axioms integer1
#print axioms integer2
#print axioms integer3
#print axioms integer4
#print axioms integer5
#print axioms integer6
#print axioms integer7
#print axioms integer8
end Vertical
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
