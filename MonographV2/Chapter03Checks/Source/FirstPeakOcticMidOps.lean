import FirstPeakOcticMidSectionDataCheck
import FirstPeakOcticMidDivideDataCheck

/-! The full eleven equations over the exact monic tables. All 31 free target coefficients are kept. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

def nilE := Expr.lit []
def letter (i : ℕ) := Expr.lit (atom (i-1) 0)
def lead := num 120*letter 1*letter 2+letter 13
def entryWord := num (1/3)*letter 42
def Ast := letter 1+num (3/8)*letter 11
def Bst := letter 2+num (3/8)*letter 12
def Gst := letter 4
def Xst := letter 5
def Tst := letter 6
def Ust := letter 7
def Cst := letter 8
def Sst := letter 9
def Rst := letter 10


def Yst (i : ℕ) :=
  if i<21 then letter (21+i)
  else match i with
    | 21 => letter 20
    | 22 => letter 19
    | 23 => letter 17
    | 24 => letter 18
    | 25 => letter 15
    | 26 => letter 16
    | 27 => letter 13+num (7/8)*letter 11*letter 12
    | 28 => letter 14
    | 29 => letter 12
    | 30 => letter 11
    | 32 => num 1
    | _ => nilE
def P (j : ℕ) := Expr.lit (diff 0 M T V j)
def L (j : ℕ) := Expr.lit (diff 0 T V W j)
def Z (j : ℕ) := Expr.lit (diff 0 Y D Q j)
def J (j : ℕ) := Expr.lit (diff 0 Q B H j)
def R (i : ℕ) := Z i-Z 8*slot B i
def Dst (i : ℕ) := slot T i+Tst*slot W i+(if i=2 then Sst else nilE)+
    (if i=1 then Rst else nilE)+(if i=0 then Cst else nilE)
def Bslot (i : ℕ) := slot V i-(Xst*slot U i+(if i=0 then Ust else nilE))
def line (i j : Expr) := letter 12*i+letter 11*j

def eqn : ℕ → Expr
  | 0 => J 7
  | 1 => J 6
  | 2 => J 5
  | 3 => J 3-num (1/8)*line (J 6) (J 5)
  | 4 => R 11
  | 5 => R 10
  | 6 => R 9
  | 7 => R 7-num (1/4)*line (R 10) (R 9)
  | 8 => R 6
  | 9 => R 5
  | 10 => R 3-num (1/8)*line (R 6) (R 5)
  | _ => nilE

theorem yslots : (List.range 33).all (fun i => Expr.agrees 0 (slot Y i) (Yst i))=true :=
  by decide +kernel
theorem dslots : (List.range 13).all (fun i => Expr.agrees 0 (slot D i) (Dst i))=true :=
  by decide +kernel
theorem bslots : (List.range 9).all (fun i => Expr.agrees 0 (slot B i) (Bslot i))=true :=
  by decide +kernel


def HighInput {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :=
  (letter 42).read x=(Xst*lead).read x

theorem letter_read {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R) (i : ℕ)
    (p : 0 < i) (h : i ≤ 42) : (letter i).read x=x i := by
  have g := value_atom x (i:=i-1) (d:=0) (by omega) (by decide)
  rw [pow_zero,one_mul,Nat.sub_add_cancel p] at g
  exact g


#print axioms yslots
#print axioms dslots
#print axioms bslots
#print axioms letter_read
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
