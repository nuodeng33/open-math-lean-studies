module

public import PairC.TurnLast

/-! PAIR-CHARTS. All moving coordinates along the explicit arc. No positive-root convention is needed. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

namespace Arc
open Turn
variable (y : Data) (t : ℝ)

def j := y.2.1 0
def r := y.2.1 3
def s := y.2.1 4
def m := y.2.2 0 - j y^2/4
def k := 2*s y / r y
def R₀ := -(r y)*y.1 5 + y.1 0*s y
def L₁ := y.2.2 3
def L₂ := y.2.2 4 - R₀ y
def L₃ := y.2.2 5 + j y*s y/2 + y.1 0*R₀ y

def P := lo (m y) t
def Q := hi (m y) (k y) t
def Δ := det (m y) (k y) (j y) t
def A₁ := j y*y.2.1 1 - 2*y.2.2 1
def A₂ := j y*y.2.1 2 - 2*y.2.2 2
def U₁ := Turn.U (m y) (k y) (j y) (y.1 5) (y.2.1 1) (A₁ y) (L₁ y) t
def U₂ := Turn.U (m y) (k y) (j y) (y.1 6) (y.2.1 2) (A₂ y) (L₂ y) t
def C₁ := Turn.C (m y) (k y) (j y) (y.1 5) (y.2.1 1) (A₁ y) (L₁ y) t
def C₂ := Turn.C (m y) (k y) (j y) (y.1 6) (y.2.1 2) (A₂ y) (L₂ y) t
def M₁ := Turn.M (m y) (k y) (j y) (y.1 5) (y.2.1 1) (A₁ y) (L₁ y) t
def M₂ := Turn.M (m y) (k y) (j y) (y.1 6) (y.2.1 2) (A₂ y) (L₂ y) t
def J₁ := Turn.J (m y) (k y) (j y) (y.1 5) (y.2.1 1) (A₁ y) (L₁ y) t
def J₂ := Turn.J (m y) (k y) (j y) (y.1 6) (y.2.1 2) (A₂ y) (L₂ y) t

def W := solved (P y t) (Q y t) (k y) (r y) (L₃ y) t
  (J₁ y t) (J₂ y t) (M₂ y t) (C₁ y t)

def R := -(r y)*y.1 5 + (y.1 0+t*U₁ y t)*W y t

def moveBase : Base :=
  ![y.1 0,y.1 1,t*U₁ y t,t*U₂ y t,-r y*t^2,y.1 5,y.1 6,-W y t*t^2]

def moveAux : Aux := ![j y,y.2.1 1,y.2.1 2,P y t*r y,P y t*W y t]

def moveSix : Six := ![y.2.2 0,y.2.2 1,y.2.2 2,L₁ y,L₂ y+P y t*R y t,
  L₃ y-j y*P y t*W y t/2-P y t*y.1 0*R y t]

def move : Data := (moveBase y t, moveAux y t, moveSix y t)

def param : ℝ := P y t / t^2
def root : Four := ![2/t,Q y t/t^2,C₁ y t/t,C₂ y t/t]

lemma move_rho : ρ (moveBase y t) = t^2*R y t := by
  simp [ρ,moveBase,R]
  ring

lemma good_cross (ht : t ≠ 0) : Cross (move y t) (param y t) := by
  constructor <;> simp [move,moveBase,moveAux,param] <;> field_simp

end Arc

end
end MultiplicationBudget.PairC
