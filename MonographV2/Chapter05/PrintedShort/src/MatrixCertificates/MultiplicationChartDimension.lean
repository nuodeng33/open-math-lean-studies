module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Tactic

@[expose] public section

/-! Exact-degree Euclidean non-density for a finite collection of
lower-dimensional polynomial parameterizations. -/
namespace MultiplicationBudget.Dimension

open MvPolynomial

theorem chart_relation {m r : ℕ} (lt : m < r)
    (f : Fin r → MvPolynomial (Fin m) ℝ) :
    ∃ q : MvPolynomial (Fin r) ℝ, q ≠ 0 ∧
      ∀ u : Fin m → ℝ, eval (fun i=>eval u (f i)) q = 0 := by
  classical
  have dep : ¬ AlgebraicIndependent ℝ f := by
    intro h
    have hh := h.cardinalMk_le_trdeg
    simp at hh
    exact (not_le.mpr lt) hh
  rw [algebraicIndependent_iff_injective_aeval] at dep
  unfold Function.Injective at dep
  push Not at dep
  obtain ⟨a,b,h,hab⟩ := dep
  refine ⟨a-b,sub_ne_zero.mpr hab,?_⟩
  intro u
  have e : aeval f (a-b) = 0 := by rw [map_sub,h,sub_self]
  have ev := congrArg (aeval u) e
  rw [comp_aeval_apply,map_zero] at ev
  exact ev

/-- Keep the leading output coefficient nonzero when choosing a point omitted
by the closure. Each chart may use a different number of parameters. -/
theorem exists_exact_degree_outside_closure {κ : Type*} [Fintype κ]
    {r : ℕ} (counts : κ → ℕ) (small : ∀ k, counts k < r+1)
    (charts : (k : κ) → Fin (r+1) → MvPolynomial (Fin (counts k)) ℝ)
    (S : Set (Fin (r+1) → ℝ))
    (covers : ∀ v ∈ S, ∃ k, ∃ u : Fin (counts k) → ℝ, ∀ i,
      v i = eval u (charts k i)) :
    ∃ v : Fin (r+1) → ℝ, v (Fin.last r) ≠ 0 ∧ v ∉ closure S := by
  classical
  choose q hq hzero using fun k => chart_relation (small k) (charts k)
  let P : MvPolynomial (Fin (r+1)) ℝ := X (Fin.last r) * ∏ k, q k
  have pne : P ≠ 0 := mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr (fun i _=>hq i))
  have van : ∀ v ∈ S, eval v P = 0 := by
    intro v hv
    obtain ⟨k,u,ev⟩ := covers v hv
    have eqv : v = fun i=>eval u (charts k i) := funext ev
    have ep : eval v (q k) = 0 := eqv ▸ hzero k u
    dsimp [P]
    rw [map_mul,map_prod, Finset.prod_eq_zero (Finset.mem_univ k) ep, mul_zero]
  have c : closure S ⊆ {v | eval v P = 0} :=
    closure_minimal van (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
  by_contra! missing
  apply pne
  apply MvPolynomial.funext
  intro v
  rw [map_zero]
  by_cases h : v (Fin.last r)=0
  · simp [P,h]
  · exact c (missing v h)

end MultiplicationBudget.Dimension
