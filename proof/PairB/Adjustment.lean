module

public import PairB.Trials

/-! Solving the last three equations adjusts precisely three free rows, even if the determinants vanish. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
noncomputable section

def atScale (z : Data) (b : ℝ) : Triple :=
  ![z.2.1 0+z.1 5,z.2.1 1+z.1 6,-z.1 4*b+z.1 7]

def adjust (z : Data) (b : ℝ) (v : Triple) : Data :=
  (z.1,![z.2.1 0,z.2.1 1,-z.1 4*b,-z.1 7*b],
    ![z.2.2 0,z.2.2 1,z.2.2 2,z.2.2 3+(v 0-y z b 0),
      z.2.2 4+(v 1-y z b 1),z.2.2 5+(v 2-y z b 2)])

def direct (z : Data) (b B : ℝ) := adjust z b (B • atScale z b)

variable {z : Data} {v w : Triple} {b B t : ℝ}

lemma linear.base (h : linear z b) : atScale z b = x z := by
  rw [atScale,x,h.1]

lemma adjusted_linear (z : Data) (b : ℝ) (v : Triple) :
    linear (adjust z b v) b := ⟨rfl,rfl⟩

lemma adjusted_x (z : Data) (b : ℝ) (v : Triple) :
    x (adjust z b v) = atScale z b := rfl

lemma adjusted_y (z : Data) (b : ℝ) (v : Triple) : y (adjust z b v) b = v := by
  ext i
  fin_cases i <;> simp [y,first,second,third,c,f,n,adjust] <;> ring

lemma adjust_id (h : linear z b) : adjust z b (y z b) = z := by
  refine Prod.ext rfl ?_
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [adjust,h.1,h.2]
  funext i
  fin_cases i <;> simp [adjust]

lemma direct_trial (z : Data) (b B : ℝ) : exactTrial (direct z b B) b B :=
  ⟨adjusted_linear ..,adjusted_y ..⟩

lemma exactTrial.direct_id (h : exactTrial z b B) : direct z b B = z := by
  rw [direct,h.1.base,←h.2,adjust_id h.1]

end
end MultiplicationBudget.PairB
