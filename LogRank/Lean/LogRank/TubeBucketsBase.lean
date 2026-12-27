module

public import LogRank.SparseBuckets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod

/-! A common small set of exceptional coordinate buckets for many
rows. The coordinates are partitioned before the rows are selected.
The rank statement needs only the covering property of the buckets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tube

variable {X Y I : Type} {L r b A p D : ℕ}

/-- Concatenate actual column bases from an arbitrary finite cover.
Overlaps are allowed and do not invalidate the upper bound. -/
theorem rank_cover [Finite X] [Fintype I] (M : Matrix X Y ℝ)
    (J : I → Finset Y) (h : ∀ y, ∃ i, y ∈ J i) :
    M.rank ≤ ∑ i, (M.submatrix id (Subtype.val : ↥(J i) → Y)).rank := by
  let N (i : I) := M.submatrix id (Subtype.val : ↥(J i) → Y)
  choose c _ he using fun i => code_columns (N i)
  let B (a : Σ i, Fin (N i).rank) := (N a.1).col (c a.1 a.2)
  have hsub : Submodule.span ℝ (Set.range M.col) ≤ Submodule.span ℝ (Set.range B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    obtain ⟨i,hi⟩ := h y
    have hy : M.col y ∈ Submodule.span ℝ (Set.range (N i).col) :=
      Submodule.subset_span ⟨⟨y,hi⟩,rfl⟩
    rw [← he i] at hy
    refine Submodule.span_mono ?_ hy
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨i,j⟩,rfl⟩
  have ht := (Submodule.finrank_mono hsub).trans (finrank_range_le_card (R := ℝ) B)
  rw [Matrix.finrank_span_range_col,Fintype.card_sigma] at ht
  simpa only [Fintype.card_fin] using ht

/-- On at most k exceptional pieces, use their full sizes. -/
theorem rank_glue [Finite X] (M : Matrix X Y ℝ)
    (J : Fin L → Finset Y) (B : Finset (Fin L)) (h : ∀ y, ∃ i, y ∈ J i)
    (hs : ∀ i, (J i).card ≤ D)
    (hc : ∀ i ∉ B, (M.submatrix id (Subtype.val : ↥(J i) → Y)).rank ≤ p) :
    M.rank ≤ L*p + B.card*D := by
  apply (rank_cover M J h).trans
  calc
    _ ≤ ∑ i : Fin L, (p + if i ∈ B then D else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ B
      · rw [ite_eq_left hi]
        apply (Matrix.rank_le_card_width _).trans
        rw [Fintype.card_coe]
        exact (hs i).trans (Nat.le_add_left _ _)
      rw [ite_eq_right hi,Nat.add_zero]
      exact hc i hi
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        ← Finset.sum_filter,Finset.sum_const]
      simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,smul_eq_mul]

/-- L disjoint coordinate buckets, each of size at most ⌊r/L⌋+1. -/
theorem split (r : ℕ) (hL : 0 < L) :
    ∃ c : Fin r → Fin L, ∀ i, (Finset.univ.filter (fun y => c y = i)).card ≤ r/L+1 := by
  let D := r/L+1
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Fin L × Fin D) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.lt_mul_div_succ r hL).le
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun y => (φ y).1,fun i => ?_⟩
  have hc : (Finset.univ.filter (fun y => (φ y).1 = i)).card ≤
      (({i} : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin D))).card :=
    Finset.card_le_card_of_injOn φ
      (fun _ hy => Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr
        (Finset.mem_filter.mp hy).2,Finset.mem_univ _⟩) φ.injective.injOn
  rw [Finset.card_product,Finset.card_singleton,Finset.card_univ,Fintype.card_fin,one_mul] at hc
  exact hc

/-- At most A b buckets have energy strictly above 1/A. -/
theorem bad_count (E : Fin r → ℝ) (hA : 0 < A) (h : ∑ y, (E y)^2 ≤ (b : ℝ))
    (c : Fin r → Fin L) :
    (Finset.univ.filter (fun i =>
      1 / (A : ℝ) < ∑ y ∈ Finset.univ.filter (fun y => c y = i), (E y)^2)).card ≤ A*b := by
  let w (i : Fin L) := ∑ y ∈ Finset.univ.filter (fun y => c y = i), (E y)^2
  let B := Finset.univ.filter fun i => 1 / (A : ℝ) < w i
  have hb : (B.card : ℝ) * (1 / (A : ℝ)) ≤ (b : ℝ) := by
    calc
      _ ≤ ∑ i ∈ B, w i := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i, w i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ _ := (Finset.sum_fiberwise Finset.univ c (fun y => (E y)^2)).trans_le h
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (Nat.cast_pos.mpr hA),mul_comm (b : ℝ)] at hb
  exact (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_mul]; exact hb)

end LogRank.Tube
