module

public import MatrixCertificates.Degree30Result
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

namespace MultiplicationBudget
open Polynomial

/-- A free linear correction by any original input costs no multiplication. -/
theorem Computes.add_original {K : Type*} [Field K] {V : Space K}
    {n : ℕ} {p a : K[X]} (prog : Computes V n p) (ha : a ∈ V) :
    Computes V n (p+a) := by
  induction prog with
  | @finish V p hp => exact .finish (V.add_mem hp ha)
  | @gate V n p f g hf hg _ ih =>
    exact .gate hf hg (ih (show a ∈ V ⊔ Submodule.span K {f*g} from Submodule.mem_sup_left ha))

/-- Seven products are necessary and sufficient for every individual real
polynomial of degree 31. The seventh multiplies the degree-30 quotient by X. -/
theorem minimal_cost_degree_thirty_one (p : ℝ[X]) (hd : p.natDegree = 31) :
    Computes (inputs ℝ) 7 p ∧ ∀ n, Computes (inputs ℝ) n p → 7 ≤ n := by
  constructor
  · have degree : p.divX.natDegree=30 := by
      rw [natDegree_divX_eq_natDegree_tsub_one,hd]
    have start := six_products_cover_degree_thirty p.divX degree
    have prod := start.append_mul_input (z:=X) (Submodule.subset_span (by simp))
    have hc : C (p.coeff 0) ∈ inputs ℝ := by
      simpa [smul_eq_C_mul] using (inputs ℝ).smul_mem (p.coeff 0)
        (show (1:ℝ[X]) ∈ inputs ℝ from Submodule.subset_span (by simp))
    simpa only [divX_mul_X_add] using prod.add_original hc
  · intro n prog
    by_contra! h
    exact no_degree_31_at_most_six (by omega) inputs_degree_le_one prog hd

end MultiplicationBudget
#print axioms MultiplicationBudget.minimal_cost_degree_thirty_one
