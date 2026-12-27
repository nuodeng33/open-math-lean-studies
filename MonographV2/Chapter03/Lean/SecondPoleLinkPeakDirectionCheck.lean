import SecondPoleLinkPeakDirectionTable
import SecondPoleLinkPeakDirectionEquations

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 9600000
set_option maxRecDepth 62000
set_option exponentiation.threshold 2048


theorem div0 : check 1 12 Y T M=true := by decide +kernel
theorem div1 : check 1 12 M T V=true := by decide +kernel
theorem div2 : check 1 8 T V W=true := by decide +kernel
theorem divD : check 1 12 Y D Q=true := by decide +kernel
theorem divC : check 1 8 Q C8 J=true := by decide +kernel

def nul := Expr.lit []
def ld (i e : ℕ) := Expr.lit (atom i e)
def d := ld 0 0
def ξ := ld 1 0
def f := ld 2 0
def t := ld 3 0
def u := ld 4 0
def s := ld 5 0
def c := ld 6 0
def w := ld 7 1
def b := ld 8 1+num (3/8)*w
def g := ld 9 1
def r := ld 10 1

def L (j : ℕ) := Expr.lit (diff 1 T V W j)
def P (j : ℕ) := Expr.lit (diff 1 M T V j)
def S (j : ℕ) := Expr.lit (diff 1 Q C8 J j)
def remD (j : ℕ) := Expr.lit (diff 1 Y D Q j)
def H := slot V 3-slot V 6*slot W 1-slot V 5*slot W 2+num 2*slot W 2*slot W 1
def coeffAt (i j : ℕ) (v : Expr) : Expr := if j=i then v else nul
def gateD (j : ℕ) :=
  slot T j + t*slot W j + coeffAt 2 j s + coeffAt 1 j r + coeffAt 0 j c
def gateC (j : ℕ) :=
  slot V j - (ξ*(coeffAt 4 j (num 1)+coeffAt 2 j (slot V 6-slot W 2)+
    coeffAt 1 j (slot V 5-slot W 1))+coeffAt 0 j u)
def proposal (j : ℕ) := coeffAt 29 j w
def projected (j : ℕ) := remD j-remD 8*slot C8 j
def raw : Fin 11 → Expr :=
  ![S 7,S 6,S 5,S 3,projected 11,projected 10,projected 9,projected 7,projected 6,projected 5,projected 3]
def adjusted : Fin 11 → Expr :=
  ![raw 0,raw 1,raw 2,raw 3-num (1/8)*w*raw 1,raw 4,raw 5,raw 6,
    raw 7-num (1/4)*w*raw 5,raw 8,raw 9,raw 10-num (1/8)*w*raw 8]
def order (i : Fin 11) : ℕ := if i=1 ∨ i=5 ∨ i=8 then 0 else 1
def stamped (n : ℕ) (p : RP) := p.map (fun t => (64*t.1+n,t.2))

theorem gate_D : (List.range 13).all (fun j=>Expr.agrees 1 (slot D j) (gateD j))=true := by
  decide +kernel
theorem gate_C : (List.range 9).all (fun j=>Expr.agrees 1 (slot C8 j) (gateC j))=true := by
  decide +kernel
theorem gate_Y : (List.range 31).all (fun j=>Expr.agrees 1 (slot Y j) (proposal j))=true := by
  decide +kernel

#print axioms div0
#print axioms div1
#print axioms div2
#print axioms divD
#print axioms divC
#print axioms nul
#print axioms ld
#print axioms d
#print axioms ξ
#print axioms f
#print axioms t
#print axioms u
#print axioms s
#print axioms c
#print axioms w
#print axioms b
#print axioms g
#print axioms r
#print axioms L
#print axioms P
#print axioms S
#print axioms remD
#print axioms H
#print axioms coeffAt
#print axioms gateD
#print axioms gateC
#print axioms proposal
#print axioms projected
#print axioms raw
#print axioms adjusted
#print axioms order
#print axioms stamped
#print axioms gate_D
#print axioms gate_C
#print axioms gate_Y

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
