import BReflection.NinthPackedChart
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
def tableOdd : Fin 3→Fin 10 := ![0,2,8]
def tableEven : Fin 5→Fin 10 := ![1,4,3,5,9]
def tableMode (e : Fin 6) (u c : Bool) : Mode := ⟨decide (e.val≠0),u,c⟩
def TableCuts {K : Type*} [Field K] (z : Fin 10→K) (e : Fin 6) (d : Fin 3) (u c : Bool) : Prop :=
  z (tableOdd d)=1 ∧ (∀ i : Fin 3,i<d→ z (tableOdd i)=0) ∧
  (∀ i : Fin 5,e.val=i.val+1→ z (tableEven i)=1) ∧
  (u=true→ z 6=0) ∧ (c=true→ z 7=0)
def TableCorner {K : Type*} [Field K] (z : Fin 10→K) (e : Fin 6) (d : Fin 3) (u c : Bool) : Prop :=
  (e=5 ∧ d=1 ∧ u=false ∧ c=false ∧ ∀ i : Fin 10,i≠2→ i≠9→ z i=0) ∨
  (e=2 ∧ d=2 ∧ u=true ∧ c=false ∧ ∀ i : Fin 10,i≠8→ i≠4→ z i=0) ∨
  (e=3 ∧ d=2 ∧ u=false ∧ c=false ∧ ∀ i : Fin 10,i≠8→ i≠3→ z i=0)
def TablePending (e : Fin 6) (d : Fin 3) (u c : Bool) : Prop := (e.val ∈ ([0,1,2,3,4,5] : List ℕ)) ∧ d=0 ∧ u=false ∧ c=false
end
end MultiplicationBudget.BReflection.Ninth
