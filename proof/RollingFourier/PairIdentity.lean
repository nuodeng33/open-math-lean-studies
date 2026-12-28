module
public import RollingFourier.PairProcess

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory OriginalOuter WeightedSinc
noncomputable section

/-- Ordered sum pairs in a fixed empirical list consist exactly of
twice the unordered off-diagonal pairs, plus the diagonal.
The identity is unaffected by repeated proposal values. -/
theorem pair_count_identity (Y : ℕ → ℤ) (z : ℤ) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, if Y i + Y j = z then (1:ℝ) else 0) =
    2*(∑ i ∈ range N, ∑ j ∈ range i, if Y j+Y i=z then (1:ℝ) else 0) +
      (∑ i ∈ range N, if Y i+Y i=z then (1:ℝ) else 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    simp_rw [sum_range_succ (fun j => if Y _ + Y j = z then (1:ℝ) else 0)]
    rw [sum_add_distrib,ih]
    rw [sum_range_succ (fun i => ∑ j ∈ range i, if Y j+Y i=z then (1:ℝ) else 0)]
    have H : (∑ j ∈ range n, if Y n+Y j=z then (1:ℝ) else 0) =
        ∑ j ∈ range n, if Y j+Y n=z then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [add_comm]
    rw [H]
    ring

/-- A diagonal pair at a prescribed sum z uses one fixed source value
(at most one integer solution to 2y=z). Thus a multiplicity cap for
the full empirical list bounds the diagonal pair count by B. -/
theorem diagonal_count_bound (Y : ℕ → ℤ) (z : ℤ) (N : ℕ) (B : ℝ)
    (hB : 0 ≤ B)
    (hmult : ∀ a : ℤ, (∑ i ∈ range N, if Y i=a then (1:ℝ) else 0) ≤ B) :
    (∑ i ∈ range N, if Y i+Y i=z then (1:ℝ) else 0) ≤ B := by
  classical
  by_cases he : ∃ a : ℤ, a+a=z
  · obtain ⟨a,ha⟩ := he
    have H (i : ℕ) : Y i+Y i=z ↔ Y i=a := by omega
    simp_rw [H]
    exact hmult a
  · have H (i : ℕ) : Y i+Y i ≠ z := fun h => he ⟨Y i,h⟩
    simp [H,hB]

/-- Actual uniform normalized empirical self-convolution atom is the
ordered pair count divided by N² (not a product of independent
copies of the random list). -/
theorem empirical_pair_atom (N : ℕ) (Y : Fin N → ℤ) (_hN : 0 < N) (z : ℤ) :
    OriginalOuter.atom (prodWeight (prefixWeight : Fin N → ℝ) prefixWeight)
        (fun p => Y p.1+Y p.2) z =
      (∑ i : Fin N, ∑ j : Fin N, if Y i+Y j=z then (1:ℝ) else 0)/(N:ℝ)^2 := by
  classical
  unfold OriginalOuter.atom prodWeight prefixWeight
  rw [Fintype.sum_prod_type]
  simp only [Fintype.card_fin]
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j _
  by_cases h : Y i+Y j=z
  · simp [h,pow_two]
  · simp [h]

/-- Off-diagonal count and diagonal multiplicity cap imply the actual
normalized empirical self-convolution atom estimate cap+(2Δ+B)/T²,
exactly the expression used in the pair martingale argument. -/
theorem normalized_pair_count_bound (Y : ℕ → ℤ) (z : ℤ) (T : ℕ) (hT : 0 < T)
    (cap Δ B : ℝ) (hcap : 0 ≤ cap)
    (hoff : (∑ i ∈ range T, ∑ j ∈ range i, if Y j+Y i=z then (1:ℝ) else 0) ≤
      (∑ i ∈ range T, (i:ℝ)*cap)+Δ)
    (hdiag : (∑ i ∈ range T, if Y i+Y i=z then (1:ℝ) else 0) ≤ B) :
    (∑ i ∈ range T, ∑ j ∈ range T, if Y i+Y j=z then (1:ℝ) else 0)/(T:ℝ)^2 ≤
      cap + (2*Δ+B)/(T:ℝ)^2 := by
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hsum (U : ℕ) : (∑ i ∈ range U, (i:ℝ)) ≤ (U:ℝ)^2/2 := by
    induction U with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.cast_succ]
      nlinarith
  have hsum' : (∑ i ∈ range T, (i:ℝ)*cap) ≤ (T:ℝ)^2/2*cap := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hsum T) hcap
  rw [pair_count_identity]
  apply (div_le_iff₀ (sq_pos_of_pos hT')).2
  have hr : (cap+(2*Δ+B)/(T:ℝ)^2)*(T:ℝ)^2 = cap*(T:ℝ)^2+2*Δ+B := by
    field_simp
    ring
  rw [hr]
  linarith

end
end MultiplicationBudget.RollingFourier
