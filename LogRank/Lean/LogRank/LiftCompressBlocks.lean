module

public import LogRank.NilFailure

/-! Injective sums over input positions and a recursion for multiplying by a power sum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest.Blocks

open Finset
open scoped Classical

variable {I : Type} {h : ℕ}

def value (x : I → ℝ) (w : List I) : ℝ := (w.map x).prod

def powerSum (x : Fin h → I → ℝ) (A : Finset (Fin h)) (w : List I) : ℝ :=
  ∑ i ∈ A, value (x i) w

def distinct (x : Fin h → I → ℝ) : List (List I) → Finset (Fin h) → ℝ
  | [], _ => 1
  | w :: L, A => ∑ i ∈ A, value (x i) w * distinct x L (A.erase i)

/-- The list has one entry for each existing position, with repetitions retained. -/
def mergeEach (u : List I) : List (List I) → List (List (List I))
  | [] => []
  | w :: L => ((w ++ u) :: L) :: (mergeEach u L).map (List.cons w)

theorem distinct_zero (x : Fin h → I → ℝ) (L : List (List I)) (A : Finset (Fin h))
    (hl : A.card < L.length) : distinct x L A = 0 := by
  induction L generalizing A with
  | nil => simp at hl
  | cons w L ih =>
    rw [distinct]
    refine sum_eq_zero fun i hi => mul_eq_zero_of_right _ (ih _ ?_)
    rw [card_erase_of_mem hi]
    have hp := card_pos.mpr ⟨i,hi⟩
    rw [List.length_cons] at hl
    omega

private theorem list_sum {J : Type} (L : List J) (A : Finset (Fin h))
    (f : Fin h → J → ℝ) :
    (∑ i ∈ A, (L.map (f i)).sum) = (L.map fun a => ∑ i ∈ A, f i a).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

theorem distinct_step (x : Fin h → I → ℝ) (A : Finset (Fin h)) (u : List I)
    (L : List (List I)) :
    distinct x L A * powerSum x A u =
      distinct x (L ++ [u]) A + ((mergeEach u L).map fun K => distinct x K A).sum := by
  induction L generalizing A with
  | nil => simp [distinct,powerSum,mergeEach]
  | cons w L ih =>
    have hi (i : Fin h) (hi : i ∈ A) :
        value (x i) w * distinct x L (A.erase i) * powerSum x A u =
        value (x i) w * distinct x (L ++ [u]) (A.erase i) +
        (value (x i) (w ++ u) * distinct x L (A.erase i) +
          ((mergeEach u L).map fun K => value (x i) w * distinct x K (A.erase i)).sum) := by
      have ht : powerSum x A u = value (x i) u + powerSum x (A.erase i) u :=
        (add_sum_erase _ (fun j => value (x j) u) hi).symm
      have hv : value (x i) (w ++ u) = value (x i) w * value (x i) u := by
        simp only [value,List.map_append,List.prod_append]
      rw [ht,hv,mul_add,mul_assoc _ (distinct x L (A.erase i)) (powerSum _ _ _),ih,
        mul_add,← List.sum_map_mul_left]
      ring
    rw [distinct,sum_mul,sum_congr rfl hi,sum_add_distrib,sum_add_distrib,
      list_sum (mergeEach u L) A (fun i K => value (x i) w * distinct x K (A.erase i))]
    simp only [List.cons_append,mergeEach,List.map_cons,List.sum_cons,List.map_map,
      Function.comp_def,distinct]

end LogRank.NilTest.Blocks
