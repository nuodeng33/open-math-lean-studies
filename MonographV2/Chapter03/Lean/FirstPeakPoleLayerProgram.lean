import FirstPeakPoleLayerTable3

/-! First-coordinate powers encode the physical scale. The formal odd symbol is independent. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 62000000
set_option maxRecDepth 94000


def sym (i k : ℕ) := Expr.lit (atom i k)
def nul := Expr.lit []
def one := num 1
def W29 := sym 15 3
def shift := num 2*sym 10 2-sym 11 2
def a := sym 0 2+num (1/3)*shift
def b := W29*(sym 1 3+num (2/5))
def d := sym 2 1
def s := sym 3 1
def g := W29*sym 4 4
def x := sym 5 1
def t := sym 6 2+num (1/18)*shift
def u := sym 7 2+num (1/9)*shift
def r := W29*sym 9 2
def l (j : ℕ) := Expr.lit (diff 11 T V W j)
def p (j : ℕ) := Expr.lit (diff 11 M T V j)
def rem (j : ℕ) := Expr.lit (diff 11 Y D Q j)
def row (j : ℕ) := rem j-rem 8*slot V j
def small (j : ℕ) := Expr.lit (diff 11 Q B H j)
def h := slot V 3-slot V 6*slot W 1-slot V 5*slot W 2+num 2*slot W 2*slot W 1
def j0 := l 3-slot W 2*g-slot W 1*one
def ninth := row 9-slot V 6*row 11
def seventh := row 7-slot V 6*ninth-slot V 5*row 10-slot V 4*row 11
def slope := num 2*(s*slot V 4+r*slot V 5)-p 6-num 2*t*l 6-
  (num 2*s*slot V 6-p 8)*slot V 6
def off (i : ℕ) := row i-row 10*(slot V (i-2)-slot V 6*slot V i)-ninth*slot V (i-1)
def r1 (i : ℕ) := Expr.lit (diff 11 YY1 V HH1 i)
def r2 (i : ℕ) := Expr.lit (diff 11 YY2 V HH2 i)
def r3 (i : ℕ) := Expr.lit (diff 11 YY3 V HH3 i)
def adjust (i : ℕ) :=
  h*(slot V 5*slot V i-slot V (i-3))+
    (r1 i+(x*(r2 i+x*r3 i)-
      (if i=6 then s else if i=5 then r else s*slot U 1+r*slot U 2)))
def lift3 (f : ℕ → Expr) :=
  f 3-slot W 2*f 5-(slot W 1+(j0-p 11))*f 6
def lift5 (f : ℕ → Expr) := f 5-g*f 6
def program : List Expr :=
  [small 7,small 6,lift5 small,lift3 small,row 10,ninth,slope,row 6,row 11,seventh,
    lift5 off,lift3 off,nul-h,j0,lift5 adjust,lift3 adjust-t*h]

def predicted (i : ℕ) (p : RP) : Expr :=
  if i=1 ∨ i=4 ∨ i=6 ∨ i=7 then Expr.lit p else W29*Expr.lit p

theorem length_program : program.length=16 := by decide +kernel

#print axioms length_program
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
