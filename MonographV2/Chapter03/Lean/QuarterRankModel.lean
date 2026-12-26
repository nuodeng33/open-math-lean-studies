import BQuarterTwist.Quad
import Mathlib.Tactic
namespace MultiplicationBudget.BReflection.QuarterRank
open Polynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
variable {R:Type} [CommRing R]
/-- Literal original quarter-jet four-column model. Identification with the
actual G₀/H map is a separate named theorem, not assumed by this core. -/
abbrev Source (R:Type):=Fin 31→R
abbrev Quad := MF25.BQuarterTwist.Quad

def oct (x:Source R) : Quad R[X] :=
  ⟨X^2+C (x 1)*X+C (x 0),C (x 13)*X+C (x 14),
    C (x 21)*X+C (x 22),C (x 29)⟩
def seventh (x:Source R):R:=x 29+x 13*x 23+x 21*x 15-2*x 13*x 21
def twelve (x:Source R) : Quad R[X] :=
  ⟨X^3+C (x 4)*X^2+C (x 3)*X+C (x 2),
    C (x 15)*X^2+C (x 16)*X+C (x 17),
    C (x 23)*X^2+C (x 24)*X+C (x 25),
    C (seventh x)*X+C (x 30)⟩
def low (a b c d:R):Quad R[X]:=⟨C a+C b*X,C c,C d,0⟩
def scalar (a:R):Quad R[X]:=⟨C a,0,0,0⟩
def upoly (x:Source R):=low (x 6) (x 7) (x 18) (x 26)
def vpoly (x:Source R):=low (x 8) (x 9) (x 19) (x 27)
def rpoly (x:Source R):=low (x 11) (x 12) (x 20) (x 28)
def out (x:Source R):Quad R[X]:=
  let d:=twelve x
  let c:=oct x
  MF25.BQuarterTwist.Quad.add (MF25.BQuarterTwist.Quad.add (MF25.BQuarterTwist.Quad.originalMul d
    (MF25.BQuarterTwist.Quad.add (MF25.BQuarterTwist.Quad.originalMul c (MF25.BQuarterTwist.Quad.add (MF25.BQuarterTwist.Quad.add d (MF25.BQuarterTwist.Quad.originalMul (scalar (x 5)) c)) (upoly x))) (vpoly x)))
    (MF25.BQuarterTwist.Quad.originalMul (scalar (x 10)) c)) (rpoly x)

def fixedIndex (i:Fin 16):Fin 31 := ⟨4*(i.val/2)+i.val%2,by omega⟩
def oddIndex (i:Fin 15):Fin 31 := ⟨4*(i.val/2)+2+i.val%2,by omega⟩
def fixedOut (x:Source R):Fin 16→R:=fun i=>if i.val%2=0 then (out x).a.coeff (i.val/2) else (out x).b.coeff (i.val/2)
def oddOut (x:Source R):Fin 15→R:=fun i=>if i.val%2=0 then (out x).c.coeff (i.val/2) else (out x).d.coeff (i.val/2)

lemma fixedIndex_inj : Function.Injective fixedIndex := by
  intro i j h;apply Fin.ext
  have H:=congrArg Fin.val h
  change 4*(i.val/2)+i.val%2=4*(j.val/2)+j.val%2 at H
  omega
lemma fixed_even_coeff (x:Source R) (i:Fin 8) : fixedOut x ⟨2*i.val,by omega⟩=(out x).a.coeff i.val := by fin_cases i <;> rfl
lemma fixed_first_coeff (x:Source R) (i:Fin 8) : fixedOut x ⟨2*i.val+1,by omega⟩=(out x).b.coeff i.val := by fin_cases i <;> rfl
lemma odd_second_coeff (x:Source R) (i:Fin 8) : oddOut x ⟨2*i.val,by omega⟩=(out x).c.coeff i.val := by fin_cases i <;> rfl
lemma odd_mixed_coeff (x:Source R) (i:Fin 7) : oddOut x ⟨2*i.val+1,by omega⟩=(out x).d.coeff i.val := by fin_cases i <;> rfl

def C0 (x:Source R) := (oct x).a
def D0 (x:Source R) := (twelve x).a
def U0 (x:Source R) := (upoly x).a
def V0 (x:Source R) := (vpoly x).a
def R0 (x:Source R) := (rpoly x).a
def C1 (x:Source R) := (oct x).b
def D1 (x:Source R) := (twelve x).b
def C2 (x:Source R) := (oct x).c
def D2 (x:Source R) := (twelve x).c
def C3 (x:Source R) := (oct x).d
def D3 (x:Source R) := (twelve x).d
def Q0 (x:Source R) := C0 x*(D0 x+C (x 5)*C0 x+U0 x)+V0 x
def P0 (x:Source R) := D0 x+C (2*x 5)*C0 x+U0 x
def Bc (x:Source R) := P0 x*D0 x+C (x 10)
def Bd (x:Source R) := Q0 x+C0 x*D0 x

def rawM (x:Source R) := Bc x*C2 x+Bd x*D2 x+C0 x*D0 x*C (x 26)+D0 x*C (x 27)+C (x 28)
def rawH (x:Source R) := Bc x*C3 x+Bd x*D3 x+
  D0 x*(C (2*x 5)*C1 x*C2 x+C1 x*(D2 x+C (x 26))+C2 x*(D1 x+C (x 18)))+
  D2 x*(P0 x*C1 x+C0 x*(D1 x+C (x 18))+C (x 19))+
  D1 x*(P0 x*C2 x+C0 x*(D2 x+C (x 26))+C (x 27))

lemma actual_M (x:Source R) : (out x).c=rawM x := by
  simp only [out,MF25.BQuarterTwist.Quad.add,MF25.BQuarterTwist.Quad.originalMul,
    scalar,low,upoly,vpoly,rpoly,
    rawM,Bc,Bd,Q0,P0,C0,D0,U0,V0,C2,D2,C_mul,map_ofNat]
  ring
lemma actual_H (x:Source R) : (out x).d=rawH x := by
  simp only [out,MF25.BQuarterTwist.Quad.add,MF25.BQuarterTwist.Quad.originalMul,
    scalar,low,upoly,vpoly,rpoly,
    rawH,Bc,Bd,Q0,P0,C0,D0,U0,V0,C1,D1,C2,D2,C3,D3,C_mul,map_ofNat]
  ring

/-- The fixed outputs depend only on the 21 actual fixed source labels. -/
lemma fixedOut_congr (x y:Source R) (h:∀ i:Fin 31,i.val<21→x i=y i) : fixedOut x=fixedOut y := by
  have ha : (out x).a=(out y).a := by
    simp only [out,MF25.BQuarterTwist.Quad.add,MF25.BQuarterTwist.Quad.originalMul,
      scalar,oct,twelve,low,upoly,vpoly,rpoly]
    simp only [h _ (by decide : (0:Fin 31).val<21),h _ (by decide : (1:Fin 31).val<21),h _ (by decide : (2:Fin 31).val<21),h _ (by decide : (3:Fin 31).val<21),h _ (by decide : (4:Fin 31).val<21),h _ (by decide : (5:Fin 31).val<21),h _ (by decide : (6:Fin 31).val<21),h _ (by decide : (7:Fin 31).val<21),h _ (by decide : (8:Fin 31).val<21),h _ (by decide : (9:Fin 31).val<21),h _ (by decide : (10:Fin 31).val<21),h _ (by decide : (11:Fin 31).val<21),h _ (by decide : (12:Fin 31).val<21)]
  have hb : (out x).b=(out y).b := by
    simp only [out,MF25.BQuarterTwist.Quad.add,MF25.BQuarterTwist.Quad.originalMul,
      scalar,oct,twelve,low,upoly,vpoly,rpoly]
    simp only [h _ (by decide : (0:Fin 31).val<21),h _ (by decide : (1:Fin 31).val<21),h _ (by decide : (2:Fin 31).val<21),h _ (by decide : (3:Fin 31).val<21),h _ (by decide : (4:Fin 31).val<21),h _ (by decide : (5:Fin 31).val<21),h _ (by decide : (6:Fin 31).val<21),h _ (by decide : (7:Fin 31).val<21),h _ (by decide : (8:Fin 31).val<21),h _ (by decide : (9:Fin 31).val<21),h _ (by decide : (10:Fin 31).val<21),h _ (by decide : (13:Fin 31).val<21),h _ (by decide : (14:Fin 31).val<21),h _ (by decide : (15:Fin 31).val<21),h _ (by decide : (16:Fin 31).val<21),h _ (by decide : (17:Fin 31).val<21),h _ (by decide : (18:Fin 31).val<21),h _ (by decide : (19:Fin 31).val<21),h _ (by decide : (20:Fin 31).val<21)]
  funext i
  unfold fixedOut
  rw [ha,hb]

#print axioms actual_M
#print axioms actual_H
#print axioms fixedOut_congr
end
end MultiplicationBudget.BReflection.QuarterRank
