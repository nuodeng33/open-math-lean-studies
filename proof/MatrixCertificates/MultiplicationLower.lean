module

public import MatrixCertificates.MultiplicationScaling

@[expose] public section

namespace MultiplicationBudget
open Polynomial

theorem Computes.append_mul_input {K : Type*} [Field K] {V : Space K} {p z : K[X]} {n : ℕ}
    (prog : Computes V n p) (hz : z ∈ V) : Computes V (n+1) (p*z) := by
  induction prog with
  | @finish V p hp =>
    apply Computes.gate hp hz
    apply Computes.finish
    exact (show Submodule.span K {p*z} ≤ V ⊔ Submodule.span K {p*z} from le_sup_right)
      (Submodule.mem_span_singleton_self _)
  | @gate V n p f g hf hg rest ih =>
    exact Computes.gate hf hg (ih ((show V ≤ V ⊔ Submodule.span K {f*g} from le_sup_left) hz))

theorem inputs_degree_le_one {K : Type*} [Field K] (p : K[X]) (hp : p ∈ inputs K) :
    p.natDegree ≤ 1 := by
  have inc : inputs K ≤ Polynomial.degreeLE K 1 := by
    apply Submodule.span_le.mpr
    intro f hf
    rcases hf with a | a
    · subst f; simp [Polynomial.mem_degreeLE]
    · obtain rfl : f = X := a
      simp [Polynomial.mem_degreeLE]
  exact natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp (inc hp))

/-- Even producing a single degree-30 polynomial takes at least six gates,
because one more product with X otherwise produces the excluded degree 31. -/
theorem six_le_gates_of_degree_thirty {K : Type*} [Field K] {p : K[X]} {n : ℕ}
    (hd : p.natDegree = 30) (prog : Computes (inputs K) n p) : 6 ≤ n := by
  by_contra hh
  have extra := prog.append_mul_input (z := X) (Submodule.subset_span (by simp))
  have excl := no_degree_31_at_most_six (n := n+1) (by omega) inputs_degree_le_one extra
  have hp : p ≠ 0 := by intro e; simp [e] at hd
  exact excl (by simp [natDegree_mul hp X_ne_zero,hd])

end MultiplicationBudget
#print axioms MultiplicationBudget.six_le_gates_of_degree_thirty
