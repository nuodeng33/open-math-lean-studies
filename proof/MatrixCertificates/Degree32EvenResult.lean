module

public import Mathlib.Algebra.Polynomial.Expand
public import MatrixCertificates.Degree32EvenCert
public import MatrixCertificates.Degree32EvenProgram

@[expose] public section

namespace MultiplicationBudget
open Polynomial Filter Topology
open Even32

/-- Every real polynomial of exact degree sixteen has an evaluation using
at most five nonscalar products, starting with the input and the unit. -/
theorem five_products_cover_degree_sixteen (p : ℝ[X]) (hp : p.natDegree = 16) :
    Computes (inputs ℝ) 5 p := by
  have hn := coefficients_open (open_of_modular jac_unit)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
  have nonzero : p ≠ 0 := by intro h; simp [h] at hp
  apply exact_coverage_of_local_monomial (ε := ε/2) (by positivity) ?_ p hp nonzero
  intro q hd close
  have hq : coord q ∈ Metric.ball (coord (X^16)) ε := by
    apply (dist_pi_lt_iff hε).mpr
    intro i
    change dist (q.coeff i.val) ((X^16 : ℝ[X]).coeff i.val) < ε
    rw [Real.dist_eq]
    exact (close i.val (by have := i.isLt; omega)).trans_lt (by linarith)
  obtain ⟨v,hv⟩ := hball hq
  have eq : output v = q := by
    ext i
    by_cases hi : i < 17
    · exact congrFun hv ⟨i,hi⟩
    · have hh := output_degree v
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (output v).natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]
  exact eq ▸ chart_computes v

/-- Among real degree-32 polynomials, each polynomial in X² can be
evaluated with at most six nonscalar products. -/
theorem six_products_cover_even_degree_thirty_two (p : ℝ[X]) (hp : p.natDegree = 32)
    (heven : ∃ q : ℝ[X], p = q.comp (X^2)) : Computes (inputs ℝ) 6 p := by
  obtain ⟨q,rfl⟩ := heven
  rw [natDegree_comp,natDegree_X_pow] at hp
  have hq := five_products_cover_degree_sixteen q (by omega)
  have xmem : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply Computes.gate xmem xmem
  rw [comp_eq_aeval]
  apply hq.linearImage
  change inputs ℝ ≤ Submodule.comap (aeval (X^2 : ℝ[X])).toLinearMap (inputs ℝ ⊔ Submodule.span ℝ {X*X})
  apply Submodule.span_le.mpr
  intro z hz
  rcases hz with h | h
  · subst z
    change aeval (X^2 : ℝ[X]) 1 ∈ (inputs ℝ ⊔ Submodule.span ℝ {X*X})
    rw [map_one]
    apply Submodule.mem_sup_left
    exact Submodule.subset_span (by simp)
  · obtain rfl : z=X := h
    change aeval (X^2 : ℝ[X]) X ∈ (inputs ℝ ⊔ Submodule.span ℝ {X*X})
    rw [aeval_X,pow_two]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

/-- The same six-product bound when evenness is supplied coefficientwise. -/
theorem six_products_of_odd_coefficients_zero (p : ℝ[X]) (hp : p.natDegree = 32)
    (hodd : ∀ n : ℕ, p.coeff (2*n+1) = 0) : Computes (inputs ℝ) 6 p := by
  apply six_products_cover_even_degree_thirty_two p hp
  refine ⟨contract 2 p, ?_⟩
  ext i
  rw [← expand_eq_comp_X_pow,coeff_expand (by decide : 0<2)]
  by_cases he : 2 ∣ i
  · rw [ite_eq_left he,coeff_contract (by decide : 2≠0),Nat.div_mul_cancel he]
  · rw [ite_eq_right he]
    have hi : i = 2*(i/2)+1 := by omega
    exact (congrArg p.coeff hi).trans (hodd (i/2))

end MultiplicationBudget

#print axioms MultiplicationBudget.five_products_cover_degree_sixteen
#print axioms MultiplicationBudget.six_products_cover_even_degree_thirty_two
#print axioms MultiplicationBudget.six_products_of_odd_coefficients_zero
