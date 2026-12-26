module

public import PairC.Main
public import PairPrefix.Main
public import PairRows.Unique

/-! PAIR-CHARTS. The restored C pair and the real product of two degree-twelve factors. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

abbrev Ordinary := Coeff 24 × Coeff 8

def core (p : Base) (j : ℝ) := T p^2 + C j*(T p*H p)

def rows (a : Aux) (N : Six) : MainRows := (![a 1,a 2,a 3,a 4],N)

def completed (y : Data) := core y.1 (y.2.1 0) + writeRows y.1 (rows y.2.1 y.2.2)

def Fits (y : Data) (P D : ℝ[X]) :=
  P - completed y ∈ V y.1 ∧ D - H y.1 ∈ E

def factor (p : Base) (u : Four) := T p + operand p u

def plus (p : Base) (Q x : Four) := T p + C (1/2)*(operand p Q+operand p x)
def minus (p : Base) (Q x : Four) := T p + C (1/2)*(operand p Q-operand p x)

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

lemma plus_mem (p : Base) (Q x : Four) : plus p Q x ∈ V p :=
  (V p).add_mem (T_mem p) (U_le_V p (cMul _ ((U p).add_mem (operand_mem p Q) (operand_mem p x))))

lemma minus_mem (p : Base) (Q x : Four) : minus p Q x ∈ V p :=
  (V p).add_mem (T_mem p) (U_le_V p (cMul _ ((U p).sub_mem (operand_mem p Q) (operand_mem p x))))

lemma plus_head (p : Base) (Q x : Four) : Head 12 (plus p Q x) := by
  have hh := cap_U p _ (cMul (1/2) ((U p).add_mem (operand_mem p Q) (operand_mem p x)))
  exact (T_head p).add (by omega)

lemma minus_head (p : Base) (Q x : Four) : Head 12 (minus p Q x) := by
  have hh := cap_U p _ (cMul (1/2) ((U p).sub_mem (operand_mem p Q) (operand_mem p x)))
  exact (T_head p).add (by omega)

lemma factor_mem (p : Base) (x : Four) : factor p x ∈ V p :=
  (V p).add_mem (T_mem p) (U_le_V p (operand_mem p x))

end
end MultiplicationBudget.PairCReal
