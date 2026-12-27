import BReflection.TenthGChart
namespace MultiplicationBudget.BReflection.TenthG
noncomputable section
def tableOdd : Fin 3→Fin 10 := ![0,2,8]
def tableEven : Fin 4→Fin 10 := ![1,4,3,5]
def tableMode (e : Fin 5) (c : Bool) : Mode := ⟨decide (e.val≠0),c⟩
def TableCuts {K : Type*} [Field K] (z : Fin 10→K) (e : Fin 5) (d : Fin 3) (c : Bool) : Prop :=
  z (tableOdd d)=1 ∧ (∀ i : Fin 3,i<d→ z (tableOdd i)=0) ∧ (∀ i : Fin 4,e.val=i.val+1→ z (tableEven i)=1) ∧
  (c=true→ z 7=0) ∧ z 6=0 ∧ z 9=0
def TableCorner {K : Type*} [Field K] (z : Fin 10→K) (e : Fin 5) (d : Fin 3) (c : Bool) : Prop :=
  e=3 ∧ d=0 ∧ c=false ∧ ∀ i : Fin 10,i≠0→ i≠3→ z i=0
def TablePending (e : Fin 5) (d : Fin 3) (c : Bool) : Prop := e=0 ∧ d=0 ∧ c=false
end
end MultiplicationBudget.BReflection.TenthG
