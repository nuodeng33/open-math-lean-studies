import Std

/-! Exact scalar certification for 85–89.
The extraction of the exterior coefficients and all geometry are separate.
-/
namespace Kummer.FourRows

def angle : Rat := 6/29
def c : Rat := (1+2*angle^2)/(1-2*angle^2)
def d : Rat := 2*angle/(1-2*angle^2)
def c₂ : Rat := c^2 + 2*d^2
def u₂ : Rat := 2*c*d
def h : Rat := c₂^2 + 2*u₂^2
def u₄ : Rat := 2*c₂*u₂

def W : Rat := (h+7)^2
def Z : Rat := -2*(h-1)*(h+8)
def X : Rat := -(h+7)*u₄
def Y : Rat := (2*h+7)*u₄
def A : Rat := 3*(55+9*h)*c₂/(8*W)
def B : Rat := 3*(27+5*h)*u₂/(8*W)
def D : Rat := (Y-Z*X/W)/W
def cost : Rat := 5/2+(3-Z/W)-1

def first (t : Rat) := (1+2*t^2)*A+4*t*B
def second (t : Rat) := (1+2*t^2)*B+2*t*A
def extra (t : Rat) := (1-2*t^2)*D
def s : Rat := -13/80
def t : Rat := -4/25
def mix (f : Rat → Rat) := second t * f s - second s * f t
def gamma : Rat := 2*mix extra/(mix first*cost)
def gainSq : Rat := (5/2)*gamma^2
def wanted : Rat := 149/500

theorem boost : c^2-2*d^2=1 ∧ h^2-2*u₄^2=1 := by decide +kernel

theorem comparison :
    W=19473150699839229184315456/122295567986652652247041 ∧
    Z= -15384709781341210759426560/122295567986652652247041 ∧
    X= -6033236920907230695289728/122295567986652652247041 ∧
    Y=8719628323602544858498032/122295567986652652247041 ∧
    A=1100913250956421916008047/2434143837479903648039432 ∧
    B=84843304649267038820253/608535959369975912009858 := by decide +kernel

theorem admissible :
    0<W ∧ 0<D ∧ 0<cost ∧ 2*s^2<1 ∧ 2*t^2<1 ∧
    second s<0 ∧ 0<second t ∧ 0<mix first ∧ 0<mix extra ∧
    mix second=0 := by decide +kernel

theorem amplification :
    0<gamma ∧ wanted^2 < gainSq ∧ gainSq < (3/10 : Rat)^2 := by decide +kernel

theorem endpoints :
    wanted/14 = 149/7000 ∧ (5+wanted)/19 = 2649/9500 ∧
    (5/19:Rat) < 2649/9500 := by decide +kernel

#print axioms boost
#print axioms comparison
#print axioms admissible
#print axioms amplification
#print axioms endpoints

end Kummer.FourRows
