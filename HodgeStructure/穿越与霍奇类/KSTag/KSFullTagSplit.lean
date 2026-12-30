import KSFullTagState

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter.Atlas

abbrev Fields (X : Type*) := (Fin 4 ⊕ Fin 4) → X

def lhs {X : Type*} (x : Fields X) : Four → X := x ∘ Sum.inl
def rhs {X : Type*} (x : Fields X) : Four → X := x ∘ Sum.inr

theorem ext {X : Type*} {x y : Fields X} (l : lhs x = lhs y) (r : rhs x = rhs y) :
    x=y := by
  funext i
  cases i with
  | inl j => exact congrFun l j
  | inr j => exact congrFun r j

theorem readL (s t : Vertex) (x : Ambient Eight) (i : Four) :
    applyRows (pair s t).chart.rows x (.inl i) =
      applyRows (vertex false s).chart.rows (lhs x) i := by
  let A := (vertex false s).chart.rows
  let B := (vertex true t).chart.rows
  change applyRows (KSOuter.plus A B) x (.inl i) = applyRows A (lhs x) i
  rw [KSOuter.read,KSOuter.read,Fintype.sum_sum_type]
  simp [KSOuter.plus,lhs]

theorem readR (s t : Vertex) (x : Ambient Eight) (i : Four) :
    applyRows (pair s t).chart.rows x (.inr i) =
      applyRows (vertex true t).chart.rows (rhs x) i := by
  let A := (vertex false s).chart.rows
  let B := (vertex true t).chart.rows
  change applyRows (KSOuter.plus A B) x (.inr i) = applyRows B (rhs x) i
  rw [KSOuter.read,KSOuter.read,Fintype.sum_sum_type]
  simp [KSOuter.plus,rhs]

theorem pull (s t : Vertex) (x : Ambient Eight) (q : Pair → Prop) :
    (∀ i, (pair s t).free i = false → q (applyRows (pair s t).chart.rows x i)) ↔
    (∀ i, (vertex false s).free i = false →
      q (applyRows (vertex false s).chart.rows (lhs x) i)) ∧
    (∀ i, (vertex true t).free i = false →
      q (applyRows (vertex true t).chart.rows (rhs x) i)) := by
  constructor
  · intro h
    constructor
    · intro i k
      rw [←readL s t]
      exact h _ k
    intro i k
    rw [←readR s t]
    exact h _ k
  rintro ⟨a,b⟩ (i|i) k
  · rw [readL];exact a i k
  rw [readR];exact b i k

theorem paired (s t : Vertex) (x y : Ambient Eight) :
    (pair s t).onSupport x y ↔
      (vertex false s).onSupport (lhs x) (lhs y) ∧
      (vertex true t).onSupport (rhs x) (rhs y) :=
  pull s t (y-x) (fun u => u = 0)

theorem levels (s t : Vertex) (x : Ambient Eight) :
    levelAt (pair s t) x ↔
      levelAt (vertex false s) (lhs x) ∧ levelAt (vertex true t) (rhs x) :=
  pull s t x (fun u => quotient (lambda u) = 0)

end
end KSTag