module

public import OriginalBlocks.Conditional

@[expose] public section
namespace MultiplicationBudget.OriginalBlocks
open Finset
noncomputable section

variable {n : ℕ} {B : Type} [Fintype B]

/-- After exposing all labels, the points from the selected block are
still uniform in that block. This is the precise finite dependent-tuple
sum, with all other coordinates fixed in the inner calculation. -/
theorem conditioned_count (F : Fin (n+1) → Type) [∀ i, Fintype (F i)]
    (x : ∀ i, F i → ℤ) (v : B → ℝ) (y : B → ℤ)
    (k : Fin (n+1)) (a : ℤ) (M p : ℝ)
    (inj : Function.Injective (x k))
    (hx : ∀ i, 0 ≤ (x k i:ℝ) ∧ (x k i:ℝ) ≤ M)
    (hv : ∀ b, 0 ≤ v b)
    (cap : ∀ c : ℝ, WeightedSinc.intervalMass v y c M ≤ p) :
    (∑ f : ∀ i, F i, ∑ b, if (∑ i, x i (f i))+y b = a then v b else 0) ≤
      (Fintype.card (∀ j : Fin n, F (k.succAbove j)):ℝ)*p := by
  classical
  let E := Fin.insertNthEquiv F k
  let restSum (r : ∀ j : Fin n, F (k.succAbove j)) : ℤ := ∑ j, x (k.succAbove j) (r j)
  have he : ∀ f : F k × (∀ j : Fin n, F (k.succAbove j)),
      (∑ i, x i (E f i)) = x k f.1 + restSum f.2 := by
    intro f
    rw [Fin.sum_univ_succAbove _ k]
    simp only [E,Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,restSum]
  have hsum := Fintype.sum_equiv E
    (fun f : F k × (∀ j : Fin n, F (k.succAbove j)) =>
      ∑ b, if x k f.1+restSum f.2+y b = a then v b else 0)
    (fun f : ∀ i, F i => ∑ b, if (∑ i, x i (f i))+y b = a then v b else 0)
    (fun f => by rw [he])
  rw [← hsum,Fintype.sum_prod_type,sum_comm]
  calc
    _ ≤ ∑ r : ∀ j : Fin n, F (k.succAbove j), p := by
      apply sum_le_sum
      intro r hr
      exact (single_block (x k) v y (restSum r) a M inj hx hv).trans (cap _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

/-- Conditional expectation after exposing labels: there is one uniformly
distributed retained coordinate, and no union-bound factor q0. -/
theorem conditioned_average (F : Fin (n+1) → Type) [∀ i, Fintype (F i)]
    (x : ∀ i, F i → ℤ) (v : B → ℝ) (y : B → ℤ)
    (k : Fin (n+1)) (a : ℤ) (M p : ℝ)
    (hcards : ∀ i, 0 < (Fintype.card (F i):ℝ))
    (inj : Function.Injective (x k))
    (hx : ∀ i, 0 ≤ (x k i:ℝ) ∧ (x k i:ℝ) ≤ M)
    (hv : ∀ b, 0 ≤ v b)
    (cap : ∀ c : ℝ, WeightedSinc.intervalMass v y c M ≤ p) :
    (∑ f : ∀ i, F i, ∑ b, if (∑ i, x i (f i))+y b = a then v b else 0) /
      (Fintype.card (∀ i, F i):ℝ) ≤ p/(Fintype.card (F k):ℝ) := by
  classical
  have he := Fintype.card_congr (Fin.insertNthEquiv F k)
  rw [Fintype.card_prod] at he
  have he' : (Fintype.card (∀ i, F i):ℝ) =
      (Fintype.card (F k):ℝ)*(Fintype.card (∀ j : Fin n, F (k.succAbove j)):ℝ) := by
    exact_mod_cast he.symm
  have hp : 0 < (Fintype.card (∀ j : Fin n, F (k.succAbove j)):ℝ) := by
    rw [Fintype.card_pi,Nat.cast_prod]
    exact prod_pos fun j _ => hcards (k.succAbove j)
  rw [he']
  refine (div_le_div_of_nonneg_right (conditioned_count F x v y k a M p inj hx hv cap)
    (mul_nonneg (hcards k).le hp.le)).trans_eq ?_
  field_simp

end
end MultiplicationBudget.OriginalBlocks
