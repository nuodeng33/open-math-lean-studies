module

public import LogRank.RowCodesReduced
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin

/-! Homogeneous words with a constant letter represent all
monomials of degree at most d on Boolean rows. Only the letters
of a column basis and the constant are needed for the rank bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y U V : Type}

def features (f : X → Y → Bool) (d : ℕ) : Matrix X (Fin d → Option Y) ℝ :=
  Matrix.of fun x w => ∏ i, (w i).elim (1 : ℝ) (bitMatrix f x)

@[simp] theorem features_apply (f : X → Y → Bool) (d : ℕ) (x : X) (w : Fin d → Option Y) :
    features f d x w = ∏ i, (w i).elim (1 : ℝ) (bitMatrix f x) := rfl

@[simp] theorem features_one (f : X → Y → Bool) (d : ℕ) (x : X) :
    features f d x (fun _ => none) = 1 := by
  simp

theorem features_restrict (f : X → Y → Bool) (d : ℕ) (l : U → X) (r : V → Y) :
    features (fun i j => f (l i) (r j)) d =
      (features f d).submatrix l (fun w i => Option.map r (w i)) := by
  ext i w
  simp only [Matrix.submatrix_apply,features_apply]
  apply Finset.prod_congr rfl
  intro a _
  cases w a <;> rfl

/-- Every word expands into a linear combination of words over any
given column basis, keeping the same word length. -/
theorem features_factor [Fintype Y] (f : X → Y → Bool) (d : ℕ)
    {r : ℕ} (c : Fin r → Y)
    (hc : Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
      Submodule.span ℝ (Set.range (bitMatrix f).col)) :
    ∃ B : Matrix (Fin d → Option (Fin r)) (Fin d → Option Y) ℝ,
      features f d = features (fun x i => f x (c i)) d * B := by
  let g := fun x i => f x (c i)
  have base (y : Y) : ∃ v : Fin r → ℝ, ∀ x, bitMatrix f x y = ∑ i, bitMatrix g x i * v i := by
    have hmem : (bitMatrix f).col y ∈ (bitMatrix g).mulVecLin.range := by
      rw [Matrix.range_mulVecLin]
      change _ ∈ Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c))
      rw [hc]
      exact Submodule.subset_span (Set.mem_range_self y)
    obtain ⟨v,hv⟩ := hmem
    exact ⟨v,fun x => (congrFun hv x).symm⟩
  have letter (y : Option Y) : ∃ v : Option (Fin r) → ℝ, ∀ x,
      y.elim 1 (bitMatrix f x) = ∑ i : Option (Fin r), i.elim 1 (bitMatrix g x) * v i := by
    cases y with
    | none =>
      refine ⟨fun i => i.elim 1 (fun _ => 0),fun x => ?_⟩
      rw [Fintype.sum_option]
      simp
    | some y =>
      obtain ⟨v,hv⟩ := base y
      refine ⟨fun i => i.elim 0 v,fun x => ?_⟩
      rw [Fintype.sum_option]
      simpa only [Option.elim_none,Option.elim_some,mul_zero,zero_add] using hv x
  choose v hv using letter
  refine ⟨Matrix.of fun u w => ∏ i, v (w i) (u i),?_⟩
  ext x w
  rw [Matrix.mul_apply,features_apply]
  have eq (i : Fin d) := hv (w i) x
  simp only [eq]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

/-- Restricting the original columns to a basis preserves feature rank. -/
theorem features_basis [Fintype Y] (f : X → Y → Bool) (d : ℕ) :
    ∃ c : Fin (bitMatrix f).rank ↪ Y,
      (features f d).rank = (features (fun x i => f x (c i)) d).rank := by
  classical
  obtain ⟨c,_,hc⟩ := code_columns (bitMatrix f)
  obtain ⟨B,hB⟩ := features_factor f d c hc
  refine ⟨c,le_antisymm ?_ ?_⟩
  · rw [hB]
    exact Matrix.rank_mul_le_left _ _
  rw [show features (fun x i => f x (c i)) d = _ from features_restrict f d id c]
  exact Matrix.rank_submatrix_le _ _ _

theorem features_rank [Fintype X] [Fintype Y] (f : X → Y → Bool) (d : ℕ) :
    (features f d).rank ≤ ((bitMatrix f).rank + 1)^d := by
  obtain ⟨c,hc⟩ := features_basis f d
  rw [hc]
  exact (Matrix.rank_le_card_width _).trans (by simp)

theorem features_rank_restrict [Fintype Y] [Fintype V] (f : X → Y → Bool)
    (d : ℕ) (l : U → X) (r : V → Y) :
    (features (fun i j => f (l i) (r j)) d).rank ≤ (features f d).rank := by
  classical
  rw [features_restrict]
  exact Matrix.rank_submatrix_le _ _ _

theorem features_row_ne_zero (f : X → Y → Bool) (d : ℕ) (x : X) :
    (features f d).row x ≠ 0 := by
  intro h
  have he : features f d x (fun _ => none) = 0 := congrFun h _
  exact one_ne_zero ((features_one f d x).symm.trans he)

end LogRank
