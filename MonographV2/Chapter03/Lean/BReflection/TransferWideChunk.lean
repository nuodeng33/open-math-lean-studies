module
public import BReflection.TransferWideSoundness
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide

theorem runDAGSteps_append (p n uFuel mFuel : ℕ)
    (nodes : List (List (ℕ × ℕ))) (a b : List (ℕ × List (ℕ × ℕ))) :
    runDAGSteps p n uFuel mFuel nodes (a ++ b) =
      (runDAGSteps p n uFuel mFuel nodes a).bind (fun ns => runDAGSteps p n uFuel mFuel ns b) := by
  induction a generalizing nodes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨raw,comb⟩
    simp only [List.cons_append,runDAGSteps]
    split
    · rfl
    · exact ih _

#print axioms runDAGSteps_append
end MultiplicationBudget.BReflection.TransferWide
