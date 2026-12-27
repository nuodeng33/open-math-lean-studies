import FirstPeakLayerTable

/-! Initial forms and all terms below order eight. Powers of the first letter always encode the common scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000


def zz (i : ℕ) := Expr.lit [(i,1)]
def entry (i k : ℕ) := Expr.lit (atom i k)
def O := Expr.lit []
def Tst := entry 6 2
def Cst := entry 8 0
def Sst := entry 3 1
def Rst := entry 9 5
def Ast := entry 0 2
def Bst := entry 1 6+num (2/5)*zz 3
def Gst := entry 4 7
def Xst := entry 5 1
def Ust := entry 7 2
def Yst (i : ℕ) := if i=32 then num 1 else if i=30 then entry 10 2 else
  if i=29 then zz 3 else if i=28 then entry 12 4 else if i=27 then entry 11 5 else
  if i=26 then entry 14 6 else if i=25 then entry 13 7 else O
def P (j : ℕ) := Expr.lit (diff 7 M T V j)
def L (j : ℕ) := Expr.lit (diff 7 T V W j)
def Z (j : ℕ) := Expr.lit (diff 7 Y D Q j)
def J (j : ℕ) := Expr.lit (diff 7 Q B H j)
def R (i : ℕ) := Z i-Z 8*slot B i
def delta9 := R 9-slot V 6*R 11
def delta7 := R 7-slot V 6*delta9-slot V 5*R 10-slot V 4*R 11
def Dst (i : ℕ) := slot T i+Tst*slot W i+(if i=2 then Sst else O)+
    (if i=1 then Rst else O)+(if i=0 then Cst else O)
def Bslot (i : ℕ) := slot V i-(Xst*slot U i+(if i=0 then Ust else O))

theorem yslots : (List.range 33).all (fun i => Expr.agrees 7 (slot Y i) (Yst i))=true :=
  by decide +kernel
theorem dslots : (List.range 13).all (fun i => Expr.agrees 7 (slot D i) (Dst i))=true :=
  by decide +kernel
theorem bslots : (List.range 9).all (fun i => Expr.agrees 7 (slot B i) (Bslot i))=true :=
  by decide +kernel

#print axioms yslots
#print axioms dslots
#print axioms bslots
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
