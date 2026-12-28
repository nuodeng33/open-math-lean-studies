module

public import AIndexGrid.Cell
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace MultiplicationBudget.AIndexGrid
open Finset
open scoped BigOperators
noncomputable section

theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, (f (j+1)-f j)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

def balance (h v : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  h i j+v (i+1) j-h i (j+1)-v i j

def boundary (h v : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  (∑ i ∈ range m, (h i 0-h i n)) + (∑ j ∈ range n, (v m j-v 0 j))

theorem grid_balance (h v : ℕ → ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, balance h v i j) = boundary h v m n := by
  unfold balance boundary
  have hh (i : ℕ) : (∑ j ∈ range n, (h i j-h i (j+1))) = h i 0-h i n := by
    calc
      _ = -(∑ j ∈ range n, (h i (j+1)-h i j)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [telescope]; ring
  calc
    _ = ∑ i ∈ range m, ∑ j ∈ range n,
      ((h i j-h i (j+1))+(v (i+1) j-v i j)) := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        ring
    _ = (∑ i ∈ range m, (h i 0-h i n)) +
      (∑ i ∈ range m, ∑ j ∈ range n, (v (i+1) j-v i j)) := by
        simp only [sum_add_distrib,hh]
    _ = _ := by
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      exact telescope (fun i => v i j) m

theorem grid_exception (h v : ℕ → ℕ → ℝ) (m n : ℕ) (E : Finset (ℕ × ℕ))
    (hE : E ⊆ (range m).product (range n))
    (hgood : ∀ i ∈ range m, ∀ j ∈ range n, (i,j) ∉ E → balance h v i j = 0) :
    boundary h v m n = ∑ ij ∈ E, balance h v ij.1 ij.2 := by
  rw [← grid_balance]
  rw [← sum_product (f := fun ij : ℕ × ℕ => balance h v ij.1 ij.2)]
  exact (sum_subset hE (by
    intro ij hij hnot
    have he := mem_product.mp hij
    exact hgood ij.1 he.1 ij.2 he.2 hnot)).symm
end
end MultiplicationBudget.AIndexGrid
