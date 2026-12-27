import FirstPeakTenthShift
import SixthBranchTransform

/-! Two directional columns at the octic unit. The free fifth input, odd displacement and odd target are kept separate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare Tail IsLocalRing
open MF25.ReflectionSixthPacket Source Source.Calc RatJet Tenth Direction
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 66000

variable {R : Type} [CommRing R]
def input (D : Division R) (i : Bool) :=
  let P := pOf D.Y D.T
  if i then P.coeff 5-P.coeff 8*D.V.coeff 5 else P.coeff 7

def r5 := eps*(
    num (15)*letter 0*letter 2*letter 2*letter 2+
    num (-40)*letter 1*letter 2*letter 2*letter 2+
    num (-2/3)*letter 0*letter 3*letter 3+
    num (5/3)*letter 1*letter 3*letter 3+
    num (2)*letter 2*letter 2*letter 4+
    num (-2/3)*letter 3*letter 5+
    num (30)*letter 0*letter 2*letter 3*letter 6+
    num (-80)*letter 1*letter 2*letter 3*letter 6+
    num (10)*letter 2*letter 5*letter 6+
    num (-285)*letter 0*letter 2*letter 2*letter 6*letter 6+
    num (780)*letter 1*letter 2*letter 2*letter 6*letter 6+
    num (-6)*letter 2*letter 4*letter 6*letter 6+
    num (-70/3)*letter 0*letter 3*letter 6*letter 6*letter 6+
    num (200/3)*letter 1*letter 3*letter 6*letter 6*letter 6+
    num (-10/3)*letter 5*letter 6*letter 6*letter 6+
    num (255)*letter 0*letter 2*letter 6*letter 6*letter 6*letter 6+
    num (-740)*letter 1*letter 2*letter 6*letter 6*letter 6*letter 6+
    num (-4/3)*letter 4*letter 6*letter 6*letter 6*letter 6+
    num (27)*letter 0*letter 6*letter 6*letter 6*letter 6*letter 6*letter 6+
    num (-214/3)*letter 1*letter 6*letter 6*letter 6*letter 6*letter 6*letter 6)
def r7 := eps*(
    num (2/3)*letter 3*letter 4+
    num (-2)*letter 2*letter 5+
    num (45)*letter 0*letter 2*letter 2*letter 6+
    num (-120)*letter 1*letter 2*letter 2*letter 6+
    num (3)*letter 5*letter 6*letter 6+
    num (-70)*letter 0*letter 2*letter 6*letter 6*letter 6+
    num (200)*letter 1*letter 2*letter 6*letter 6*letter 6+
    num (-5)*letter 0*letter 6*letter 6*letter 6*letter 6*letter 6+
    num (12)*letter 1*letter 6*letter 6*letter 6*letter 6*letter 6)

theorem values [Algebra ℚ R] [Nontrivial R] (x : ℕ → R) (hx : x 0^(1+1)=0)
    (a : x 7=0) (u : x 1=3*x 2) (d : x 3=1) (p : x 6=0) (f : x 4=0) (g : x 5=0) :
    let D := trial (X^32+C (x 0*x 1)*X^29) (Tenth.Head.raw x) (x 0*x 6)
    input D false=0 ∧ input D true=5*x 0*x 2 := by
  have e := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (Tenth.Head.P 5-Tenth.Head.P 8*slot Tenth.Head.V 5) r5=true)
  have t := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (Tenth.Head.P 7) r7=true)
  simp only [r5,r7,Expr.read_mul,Expr.read_sub,Expr.read_add,eps_read,
    slot_read,←Tenth.Head.v_eq x hx,Tenth.Head.readP x hx,num_read,
    letter_read x (by decide : 0<42),letter_read x (by decide : 1<42),
    letter_read x (by decide : 2<42),letter_read x (by decide : 3<42),
    letter_read x (by decide : 4<42),letter_read x (by decide : 5<42),
    letter_read x (by decide : 6<42)] at e t
  have a' : x (6+1)=0 := a
  have u' : x (0+1)=3*x (1+1) := u
  have d' : x (2+1)=1 := d
  have p' : x (5+1)=0 := p
  have f' : x (3+1)=0 := f
  have g' : x (4+1)=0 := g
  simp only [a',u',d',p',f',g',zero_mul,mul_zero,add_zero,zero_add,mul_one,map_ofNat,
    map_neg] at e t
  dsimp only
  rw [←Tenth.Head.target x hx,trial,Tenth.Head.prefix_eq x hx]
  exact ⟨t,e.trans (by change _=5*x 0*x (1+1);ring)⟩

#print axioms values
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic
