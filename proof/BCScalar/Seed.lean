module

public import BCScalar.Lift

/-! PAIR-CHARTS. Every candidate family is nonempty, including at the zero residue. -/
@[expose] public section
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
noncomputable section

variable {A W Y Z : Space ℝ} {G D F f g w P : ℝ[X]} {p : Base} {s : Kind}
  {m n k : ℕ} {a b c t : ℝ}

lemma head_pow (h : 0 < n) : Head n (X^n) :=
  ⟨monic_X_pow _,natDegree_X_pow _,by rw [coeff_X_pow,ite_eq_right (by omega)]⟩

lemma true_seed (s : Kind) : s.relation (X^s.m) (X^s.n) := by
  let A := addRow E (X^8)
  let W := addRow A (X^12)
  have h₃ : Grow 3 A := by
    rw [show A = addRow E (X^4*X^4) by rw [←pow_add]]
    exact grow_E.step x4E x4E
  have h8 : (X^8 : ℝ[X]) ∈ A := newRow _ _
  have h₄ : Grow 4 W := by
    rw [show W = addRow A (X^8*X^4) by rw [←pow_add]]
    exact h₃.step h8 (oldRow x4E)
  have h12 : (X^12 : ℝ[X]) ∈ W := newRow _ _
  cases s
  · refine ⟨_,h₄.step h12 (oldRow h8),?_,oldRow h12⟩
    rw [←pow_add]
    exact newRow _ _
  refine ⟨W,h₄,_,h12,_,h12,natDegree_X_pow _,natDegree_X_pow _,?_,oldRow (oldRow h8)⟩
  rw [←pow_add]
  exact newRow _ _

def seed (s : Kind) : Candidate s :=
  ⟨X^s.m,X^s.n,head_pow (by have := s.bounds;omega),head_pow (by have := s.bounds;omega),
    subset_closure ⟨_,_,true_seed s,(natDegree_X_pow _).le,(natDegree_X_pow _).le,rfl⟩⟩

lemma centered_nonempty (s : Kind) : (centeredSet s).Nonempty :=
  ⟨_,seed s,0,rfl⟩

lemma full_nonempty (s : Kind) : (fullSet s).Nonempty :=
  ⟨_,seed s,0,1,0,one_ne_zero,rfl⟩

end
end MultiplicationBudget.BCScalar
