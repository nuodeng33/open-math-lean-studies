import FirstPeakTieRemainder

/-! Eight scalar conditions at a tied-axis constant pole. The variables ξ and η carry cx and c(u−2t). -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open MF25.ReflectionSixthPacket Source Source.Calc RatJet
namespace Tie
variable {K : Type} [Field K] [CharZero K]

def neutral (d : Division K) (i : ℕ) :=
  let p := pOf d.Y d.T
  p.coeff 8*d.V.coeff i-p.coeff i-2*d.t*d.L.coeff i

def first (d : Division K) (i : ℕ) :=
  (shiftR1 (d.Y/ₘd.T) d.V (wbar d.V d.W)).coeff i

def corrected (d : Division K) (ξ η : K) (i : ℕ) :=
  d.projected i+η*d.L.coeff i-d.projected 10*(d.V.coeff (i-2)-d.V.coeff 6*d.V.coeff i)-
    d.ninth*d.V.coeff (i-1)+ξ*(d.H*(d.V.coeff 5*d.V.coeff i-d.V.coeff (i-3))+first d i)

structure Eight (d : Division K) (ξ η : K) : Prop where
  r0 : neutral d 6=0
  r1 : neutral d 5=0
  r2 : neutral d 3=0
  r3 : (pOf d.Y d.T).coeff 7=0
  r4 : d.projected 11-ξ*d.H=0
  r5 : d.seventh+ξ*d.J=0
  r6 : corrected d ξ η 6=0
  r7 : corrected d ξ η 5=0

def hExpr := slot V 3-slot V 6*slot W 1-slot V 5*slot W 2+num 2*slot W 2*slot W 1
def jExpr := L 3-slot W 2*u 3-slot W 1*u 2
def ninthExpr := row 9-slot V 6*row 11
def seventhExpr := row 7-slot V 6*ninthExpr-slot V 5*row 10-slot V 4*row 11
def neutralExpr (i : ℕ) := P 8*slot V i-P i-num 2*u 4*L i
def correctedExpr (i : ℕ) :=
  row i+u 6*L i-row 10*(slot V (i-2)-slot V 6*slot V i)-ninthExpr*slot V (i-1)+
    u 5*(hExpr*(slot V 5*slot V i-slot V (i-3))+R1 i)

variable (x : ℕ → K) (hx : x 0^(0+1)=0)
def base (x : ℕ → K) := trial ((X:K[X])^32) (data x) 0

include hx

theorem vslot (i : ℕ) : (slot V i).read x=(base x).V.coeff i := by
  rw [slot_read,base,trial,prefix_zero _ _ rfl,←target x,←v_eq x hx,←section_eq x hx]
  rfl

theorem wslot (i : ℕ) : (slot W i).read x=(base x).W.coeff i := by
  rw [slot_read,base,trial,prefix_zero _ _ rfl,←target x,←w_eq x hx,←section_eq x hx]
  rfl

theorem lslot (i : ℕ) : (L i).read x=(base x).L.coeff i := by
  rw [readL x hx,base,trial,prefix_zero _ _ rfl,←target x,←section_eq x hx]
  rfl

theorem pslot (i : ℕ) : (P i).read x=(pOf (base x).Y (base x).T).coeff i := by
  rw [readP x hx,base,trial,prefix_zero _ _ rfl,←target x,←section_eq x hx]
  rfl

theorem hslot : hExpr.read x=(base x).H := by
  simp only [hExpr,Expr.read_mul,Expr.read_add,Expr.read_sub,num_read,vslot x hx,wslot x hx]
  rw [show algebraMap ℚ K 2=(2:K) by norm_num]
  rfl

theorem jslot : jExpr.read x=(base x).J := by
  simp only [jExpr,Expr.read_mul,Expr.read_sub,lslot x hx,wslot x hx,
    var_read x (by decide : 2<42),var_read x (by decide : 3<42)]
  rfl

theorem nslot : ninthExpr.read x=(base x).ninth := by
  rw [ninthExpr,Expr.read_sub,Expr.read_mul,vslot x hx,row_eq x hx,row_eq x hx]
  rfl

theorem sslot : seventhExpr.read x=(base x).seventh := by
  simp only [seventhExpr,Expr.read_sub,Expr.read_mul,nslot x hx,vslot x hx,row_eq x hx]
  rfl

theorem neutral_slot (i : ℕ) : (neutralExpr i).read x=neutral (base x) i := by
  simp only [neutralExpr,Expr.read_mul,Expr.read_sub,num_read,pslot x hx,vslot x hx,
    var_read x (by decide : 4<42),lslot x hx]
  rw [show algebraMap ℚ K 2=(2:K) by norm_num]
  rfl

theorem corrected_slot (i : ℕ) : (correctedExpr i).read x=corrected (base x) (x 6) (x 7) i := by
  simp only [correctedExpr,Expr.read_mul,Expr.read_add,Expr.read_sub,nslot x hx,hslot x hx,
    vslot x hx,lslot x hx,row_eq x hx,R1_eq x hx,var_read x (by decide : 5<42),
    var_read x (by decide : 6<42)]
  rfl

#print axioms hslot
#print axioms jslot
#print axioms sslot
#print axioms neutral_slot
#print axioms corrected_slot
end Tie
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
