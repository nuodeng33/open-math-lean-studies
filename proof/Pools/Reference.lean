module

public import Pools.Timeline

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {A S : Type} {d : ℕ} {x : A → ℕ} {Y : S → ℕ}

def Reference (x : A → ℕ) (d : ℕ) (Y : S → ℕ) :=
  ∃ e : S ≃ (Fin (2^d) → A), ∀ s, Y s = samples x (2^d) (e s)

lemma Reference.zero (x : A → ℕ) : Reference x 0 x := by
  refine ⟨(Equiv.funUnique (Fin 1) A).symm,?_⟩
  intro a
  simp [samples]

lemma Reference.double (h : Reference x d Y) : Reference x (d+1) (doubled Y) := by
  obtain ⟨e,eq⟩ := h
  rw [Reference,pow_succ,mul_two]
  refine ⟨((uncouple S).trans (Equiv.prodCongr e e)).trans (Fin.appendEquiv _ _),?_⟩
  intro q
  change doubled Y q = samples x _ (Fin.append (e (q false)) (e (q true)))
  rw [doubled,eq,eq]
  simp only [samples,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

lemma Reference.atoms [Fintype A] [Fintype S] (h : Reference x d Y) (a : ℕ) :
    atom Y a = atom (samples x (2^d)) a := by
  obtain ⟨e,eq⟩ := h
  exact Fintype.expect_equiv e _ _ (by intro s;rw [eq])

end
end MultiplicationBudget.Pools
