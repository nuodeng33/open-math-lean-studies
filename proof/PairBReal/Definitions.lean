module

public import PairB.Main
public import PairPrefix.Main
public import PairRows.Unique

/-! PAIR-CHARTS. Ordinary B coefficient pairs with independent visible rows from the actual fifth product. -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

abbrev Ordinary := Coeff 20 × Coeff 12

def core (p : Base) := T p*H p
def completed (y : Data) := core y.1 + writeRows y.1 y.2

def Fits (y : Data) (G D : ℝ[X]) :=
  G - completed y ∈ V y.1 ∧ D - T y.1 ∈ U y.1

def left (p : Base) (u : Four) := T p + operand p u
def right (p : Base) (b c f : ℝ) := H p + C b*Lp p + (C c*X^2+C f*X)

def mix (p : Base) (u : Four) (b c f : ℝ) : Six :=
  ![u 0, u 0*c+u 2, u 0*f+u 3,
    u 1*c+u 2*b-p 2*u 1*b+(u 0*b+u 1)*p 5,
    u 1*f+u 3*b-p 3*u 1*b+(u 0*b+u 1)*p 6,
    u 2*f+u 3*c-p 4*u 1*b+(u 0*b+u 1)*p 7]

def record (p : Base) (u : Four) (b c f : ℝ) : Data :=
  (p,![c,f,-p 4*b,-p 7*b],b • Z p + mix p u b (c+b*p 2) (f+b*p 3))

def readInput (z : Data) (b k : ℝ) : Four :=
  ![first z b,k,second z b,third z b]

lemma left_mem (p : Base) (u : Four) : left p u ∈ V p :=
  (V p).add_mem (T_mem p) (U_le_V p (operand_mem p u))

lemma right_mem (p : Base) (b c f : ℝ) : right p b c f ∈ U p :=
  (U p).add_mem ((U p).add_mem (H_mem p) (E_le_U p (cMul _ (Lp_mem p))))
    (E_le_U p (E.add_mem (cMul _ x2E) (cMul _ xE)))

lemma right_eq (p : Base) (b c f : ℝ) :
    right p b c f = operand p ![1,b,c+b*p 2,f+b*p 3] := by
  simp [right,Lp,operand];ring

end
end MultiplicationBudget.PairBReal
