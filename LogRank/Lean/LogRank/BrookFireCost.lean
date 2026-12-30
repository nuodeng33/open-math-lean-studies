module

public import LogRank.BrookFireTensor
public import LogRank.BrookChainNorm
public import LogRank.BrookChainDiagonal

/-! The same tape factor works in the two orientations of a filtered branch. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {d h n : ℕ}

variable {A : BranchMap I h} {a c τ : I → ℝ} {U B R : ℝ}

theorem diag_cost [DecidableEq I] {u : I → ℝ} (hu : ∀ i, (u i)^2 ≤ U) : Cost (diagonal u) U := by
  intro x
  rw [en_sum,en_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal,mul_pow]
  exact mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)

omit [Fintype I] in
theorem tape_sq (hτ : ∀ i, (τ i)^2 ≤ R) (x : Tape I h) :
    (∏ j, τ (x j))^2 ≤ R^h := by
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => hτ (x j))).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin]

theorem screened_cost (hA : Cost A U) (hu : 0 ≤ U)
    (ha : ∀ i, |a i| ≤ 1) (hc : ∀ i, (c i)^2 ≤ B) (hb : 0 ≤ B) :
    Cost (screened A a c) (U*B) := by
  have idCost : Cost (1 : Matrix (Tape I h) (Tape I h) ℝ) 1 := by
    intro x
    rw [one_mulVec,one_mul]
  have h := ((ChainBound.diagonal_cost ha).comp hA zero_le_one).comp
    ((diag_cost hc).kron idCost hb) (mul_nonneg zero_le_one hu)
  simpa only [one_mul,mul_one,screened] using h

theorem branch_cost (hA : Cost A U) (hu : 0 ≤ U)
    (ha : ∀ i, |a i| ≤ 1) (hc : ∀ i, (c i)^2 ≤ B) (hb : 0 ≤ B)
    (hτ : ∀ i, (τ i)^2 ≤ R) :
    Cost (branch A τ a c) (U*B*R^h) :=
  (screened_cost hA hu ha hc hb).comp
    (diag_cost (fun p : I × Tape I h => tape_sq hτ p.2)) (mul_nonneg hu hb)

theorem branch_turn (hA : Cost (Exchange.turn (screened A a c)) U) (hu : 0 ≤ U)
    (hτ : ∀ i, (τ i)^2 ≤ R) :
    Cost (Exchange.turn (branch A τ a c)) (U*R^h) := by
  rw [branch,scaleTape_turn]
  exact hA.comp (diag_cost (fun p : Tape I h × I => tape_sq hτ p.1)) hu

end Fire
end LogRank.Square.Fast.Brook
