module

public import LogRank.ScoreBatch
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-! The dimension bound is independent of the number and magnitudes
of possible real settings. It permits a common row multiplier. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Scores

open Finset MvPolynomial
variable {Z T ι : Type} [Fintype Z] [Fintype ι] {d : ℕ}

/-- Entries are evaluations of column polynomials scaled separately
at each row. Only the maximum individual degree is charged. -/
theorem rank_evaluation (M : Matrix Z T ℝ) (x : Z → ι → ℝ) (c : Z → ℝ)
    (P : T → MvPolynomial ι ℝ)
    (hp : ∀ y i, degreeOf i (P y) ≤ d) (he : ∀ z y, M z y = c z * eval (x z) (P y)) :
    M.rank ≤ (d+1)^Fintype.card ι := by
  classical
  let B (v : ι → Fin (d+1)) (z : Z) := c z * ∏ i, x z i ^ (v i).val
  have hspan : Submodule.span ℝ (Set.range M.col) ≤
      Submodule.span ℝ (Set.range B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    rw [show M.col y = ∑ v ∈ (P y).support,
        (P y).coeff v • (fun z => c z * ∏ i ∈ v.support, x z i ^ v i) from ?_]
    · apply Submodule.sum_mem
      intro v hv
      apply Submodule.smul_mem
      apply Submodule.subset_span
      let u : ι → Fin (d+1) := fun i =>
        ⟨v i,Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i hv).trans (hp y i))⟩
      refine ⟨u,?_⟩
      funext z
      unfold B
      congr 1
      symm
      apply prod_subset (subset_univ _)
      intro i _ hi
      have hz : v i = 0 := not_not.mp (fun h => hi (Finsupp.mem_support_iff.mpr h))
      simp [hz]
    funext z
    rw [Matrix.col_apply,he,MvPolynomial.eval_eq,mul_sum,Finset.sum_apply]
    exact sum_congr rfl fun v _ => by rw [Pi.smul_apply,smul_eq_mul]; ring
  rw [← Matrix.finrank_span_range_col]
  refine (Submodule.finrank_mono hspan).trans ?_
  let A := Matrix.of B
  change Module.finrank ℝ (Submodule.span ℝ (Set.range A.row)) ≤ _
  rw [Matrix.finrank_span_range_row]
  apply A.rank_le_card_height.trans
  rw [Fintype.card_fun,Fintype.card_fin]

variable {n K D : ℕ}

/-- The parameters are shared across the batch. Each coordinate has
its own polynomials, with a common row multiplier at that coordinate. -/
theorem batch_rank (w : Z → Fin n → T → ℝ)
    (x : Z → ι → ℝ) (c : Z → Fin n → ℝ) (P : Fin n → T → MvPolynomial ι ℝ)
    (hp : ∀ i y j, degreeOf j (P i y) ≤ d)
    (he : ∀ z i y, w z i y = c z i * eval (x z) (P i y)) :
    (batch w).rank ≤ (n*d+1)^Fintype.card ι := by
  apply rank_evaluation _ x (fun z => ∏ i, c z i) (fun v => ∏ i, P i (v i))
  · intro v j
    apply (degreeOf_prod_le j _ _).trans
    apply (sum_le_sum fun i _ => hp i (v i) j).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  intro z v
  simp only [batch,Matrix.of_apply,he,prod_mul_distrib,map_prod]

theorem batch_rank_total (w : Z → Fin n → T → ℝ)
    (x : Z → ι → ℝ) (c : Z → Fin n → ℝ) (P : Fin n → T → MvPolynomial ι ℝ)
    (hp : ∀ i y, (P i y).totalDegree ≤ d)
    (he : ∀ z i y, w z i y = c z i * eval (x z) (P i y)) :
    (batch w).rank ≤ (n*d+1)^Fintype.card ι :=
  batch_rank w x c P (fun i y j => (degreeOf_le_totalDegree _ j).trans (hp i y)) he

end LogRank.Scores
