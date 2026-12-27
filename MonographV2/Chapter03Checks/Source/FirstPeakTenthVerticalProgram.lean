import FirstPeakTenthVerticalRead
import FirstPeakTenthVerticalBeta
import FirstPeakPoleLayerFrame

/-! The 162-scaled nine projected coefficients evaluated by exact truncated divisions. -/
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
def eq0 := zro-P 7
def slope (i : ℕ) := P 8*slot V i-P i-num 2*letter 2*L i
def hcol := slot V 3-slot V 6*slot W 1-slot V 5*slot W 2+num 2*slot W 2*slot W 1
def jcol := L 3-slot W 2*(eps*letter 7)-slot W 1*letter 1
def nine := row 9-slot V 6*row 11
def seven := row 7-slot V 6*nine-slot V 5*row 10-slot V 4*row 11
def off (i : ℕ) :=
  row i-row 10*(slot V (i-2)-slot V 6*slot V i)-nine*slot V (i-1)
def motion (i : ℕ) := hcol*(slot V 5*slot V i-slot V (i-3))+rr i
def last (i : ℕ) :=
  off i-row 11*(if i=3 then letter 2 else zro)+letter 3*motion i+letter 4*L i

variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R)
def node := trial (poly x Y) (raw x) 0
variable [Nontrivial R] (hx : x 0^(1+1)=0)
include hx

theorem colV (i : ℕ) : (slot V i).read x=(node x).V.coeff i := by
  rw [slot_read,←v_eq x hx,←prefix_eq x hx]
  rfl

theorem colW (i : ℕ) : (slot W i).read x=(node x).W.coeff i := by
  rw [slot_read,←w_eq x hx,←prefix_eq x hx]
  rfl

theorem colL (i : ℕ) : (L i).read x=(node x).L.coeff i := by
  rw [readL x hx,←prefix_eq x hx]
  rfl

theorem colP (i : ℕ) : (P i).read x=(pOf (node x).Y (node x).T).coeff i := by
  rw [readP x hx,←prefix_eq x hx]
  rfl

theorem colH : hcol.read x=(node x).H := by
  simp only [hcol,Expr.read_mul,Expr.read_add,Expr.read_sub,colV x hx,colW x hx,num_read,map_ofNat]
  rfl

theorem colJ : jcol.read x=(node x).J := by
  simp only [jcol,Expr.read_sub,Expr.read_mul,colL x hx,colW x hx,eps_read,
    letter_read x (by decide : 7<42),letter_read x (by decide : 1<42)]
  rfl

theorem colN : eq0.read x=(node x).N := by
  rw [eq0,Expr.read_sub,zero_read,colP x hx,Division.N,show (node x).P=0 from rfl,mul_zero]

theorem colNine : nine.read x=(node x).ninth := by
  simp only [nine,Expr.read_sub,Expr.read_mul,colV x hx,row_eq x hx]
  rfl

theorem colSeven : seven.read x=(node x).seventh := by
  simp only [seven,Expr.read_sub,Expr.read_mul,colV x hx,row_eq x hx,colNine x hx]
  rfl

theorem colSlope (i : ℕ) : (slope i).read x=coefficient (node x) i := by
  simp only [slope,Expr.read_sub,Expr.read_mul,colV x hx,colL x hx,colP x hx,
    num_read,map_ofNat,letter_read x (by decide : 2<42)]
  rw [coefficient,show (node x).s=0 from rfl,show (node x).r=0 from rfl,
    show (node x).t=x 3 from rfl]
  ring

theorem colOff (i : ℕ) : (off i).read x=PolarLayer.offset (node x) i := by
  simp only [off,Expr.read_sub,Expr.read_mul,colV x hx,row_eq x hx,colNine x hx]
  rfl

theorem colMotion (i : ℕ) : (motion i).read x=PolarLayer.drift (node x) (raw x) i := by
  have q : (rr i).read x=
      (shiftR1 ((node x).Y/ₘ(node x).T) (node x).V (wbar (node x).V (node x).W)).coeff i := by
    rw [rr_eq x hx,←v_eq x hx,←w_eq x hx,←prefix_eq x hx]
    rfl
  simp only [motion,Expr.read_mul,Expr.read_sub,Expr.read_add,colH x hx,colV x hx,q,
    PolarLayer.drift,show (raw x).x=0 from rfl,show (node x).s=0 from rfl,
    show (node x).r=0 from rfl,zero_mul,add_zero,ite_self,sub_zero]

theorem colLast (i : ℕ) : (last i).read x=
    PolarLayer.offset (node x) i-(node x).projected 11*(if i=3 then (node x).t else 0)+
    x 4*PolarLayer.drift (node x) (raw x) i+x 5*(node x).L.coeff i := by
  have f : (if i=3 then letter 2 else zro).read x=if i=3 then (node x).t else 0 := by
    split
    · exact letter_read x (by decide : 2<42)
    exact zero_read x
  simp only [last,Expr.read_add,Expr.read_sub,Expr.read_mul,colOff x hx,row_eq x hx,
    colMotion x hx,colL x hx,f,letter_read x (by decide : 3<42),letter_read x (by decide : 4<42)]
  rfl

#print axioms colH
#print axioms colJ
#print axioms colN
#print axioms colSeven
#print axioms colSlope
#print axioms colLast
end Vertical
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
