module

public import LogRank.EnergyBasisGreedy

/-! The row-wise approximation applies to any selection of columns,
including a basis of actual columns of the original Boolean table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y Z : Type} {r a : ℕ} {K : ℝ}

/-- Once the selected columns span the originals, their restriction
to any row family determines the rank on that family. -/
theorem Energy.basis_rank {W : Type} (M : Matrix X Y ℝ) (c : Fin r → Y)
    (he : Submodule.span ℝ (Set.range (M.col ∘ c)) = Submodule.span ℝ (Set.range M.col))
    (l : W → X) : (M.submatrix l id).rank = (M.submatrix l c).rank := by
  let P := LinearMap.funLeft ℝ ℝ l
  have hm := congrArg (Submodule.map P) he
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_span,← Set.range_comp] at hm
  rw [← Matrix.finrank_span_range_col,← Matrix.finrank_span_range_col]
  exact congrArg (fun S : Submodule ℝ (W → ℝ) => Module.finrank ℝ S) hm.symm

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Finite real matrices with arbitrary repeated column selection.
The norms are written as their squared Euclidean sums. In particular
the result includes the zero budget and the zero-radius case. -/
theorem energy_columns (M A : Matrix X Y ℝ) (U : Matrix X Z ℝ) (V : Matrix Z Y ℝ)
    (c : Fin r → Y) (t : ℕ) (hM : M = A + U*V) (ha : A.rank ≤ a)
    (hu : ∀ x, ∑ z, (U x z)^2 ≤ K^2) (hv : ∀ y, ∑ z, (V z y)^2 ≤ 1) :
    ∃ L : Matrix X (Fin r) ℝ, L.rank ≤ a+t ∧
      ∀ x, ∑ i, (M x (c i) - L x i)^2 ≤ K^2 * (r : ℝ) / ((t : ℝ)+1) := by
  let V' := V.submatrix id c
  have hc : Energy.total V' ≤ (r : ℝ) := by
    simpa only [Fintype.card_fin] using Energy.total_le_card V' (fun i => hv (c i))
  obtain ⟨L,hL,h⟩ := Energy.greedy_total (A.submatrix id c) U V' t hu hc
  refine ⟨L,hL.trans (Nat.add_le_add_right ((Matrix.rank_submatrix_le A id c).trans ha) t),?_⟩
  have he : M.submatrix id c = A.submatrix id c + U*V' := by
    rw [hM,Matrix.submatrix_add]
    exact congrArg (A.submatrix id c + ·) (Matrix.submatrix_mul U V id id c Function.bijective_id)
  rw [← he] at h
  exact h

/-- The Euclidean norm version with explicit square roots. -/
theorem energy_columns_norm (M A : Matrix X Y ℝ) (U : Matrix X Z ℝ) (V : Matrix Z Y ℝ)
    (c : Fin r → Y) (t : ℕ) (hM : M = A + U*V) (ha : A.rank ≤ a)
    (hu : ∀ x, Real.sqrt (∑ z, (U x z)^2) ≤ K)
    (hv : ∀ y, Real.sqrt (∑ z, (V z y)^2) ≤ 1) :
    ∃ L : Matrix X (Fin r) ℝ, L.rank ≤ a+t ∧
      ∀ x, ∑ i, (M x (c i) - L x i)^2 ≤ K^2 * (r : ℝ) / ((t : ℝ)+1) :=
  energy_columns M A U V c t hM ha (fun x => (Real.sqrt_le_iff.mp (hu x)).2)
    (fun y => by simpa only [one_pow] using (Real.sqrt_le_iff.mp (hv y)).2)

/-- Fix one basis of actual columns. The same basis works
simultaneously for all approximation budgets t. -/
theorem energy_basis (f : X → Y → Bool) (A : Matrix X Y ℝ)
    (U : Matrix X Z ℝ) (V : Matrix Z Y ℝ)
    (hM : bitMatrix f = A + U*V) (ha : A.rank ≤ a)
    (hu : ∀ x, ∑ z, (U x z)^2 ≤ K^2) (hv : ∀ y, ∑ z, (V z y)^2 ≤ 1) :
    let r := (bitMatrix f).rank
    ∃ c : Fin r ↪ Y, LinearIndependent ℝ ((bitMatrix f).col ∘ c) ∧
      Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
        Submodule.span ℝ (Set.range (bitMatrix f).col) ∧
      ∀ t : ℕ, ∃ L : Matrix X (Fin r) ℝ, L.rank ≤ a+t ∧
        ∀ x, ∑ i, (bitMatrix f x (c i) - L x i)^2 ≤ K^2 * (r : ℝ) / ((t : ℝ)+1) := by
  obtain ⟨c,hi,he⟩ := code_columns (bitMatrix f)
  exact ⟨c,hi,he,fun t => energy_columns _ A U V c t hM ha hu hv⟩

end LogRank
