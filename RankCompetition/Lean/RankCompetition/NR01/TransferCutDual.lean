module

public import RankCompetition.NR01.TransferCutImage

/-! The extra directions on either side occur in the shared
span of the two partial products on the opposite side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Cuts
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ}

lemma transpose_entry (p : Pair n r) (B : Finset (Fin r)) (i j) :
    partialRow p B i j = partialRow p.flip B j i := by
  simp only [partialRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma row_eval (p : Pair n r) (B : Finset (Fin r)) (φ : Functional n) :
    evaluate (partialRow p B) φ ∈ rows p.flip B := by
  let E : Fin n → Fin n → ℝ := fun i => Pi.single i (1:ℝ)
  have he : evaluate (partialRow p B) φ =
      ∑ j, φ (E j) • partialRow p.flip B j := by
    ext i
    have h₁ : partialRow p B i = ∑ j, partialRow p B i j • E j := by
      ext j
      simp [E,Pi.single_apply,Finset.sum_apply]
    change φ (partialRow p B i) = _
    rw [h₁,map_sum,Finset.sum_apply]
    exact sum_congr rfl fun j _ => by
      rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,transpose_entry,mul_comm]
  rw [he]
  exact (rows p.flip B).sum_mem fun _ _ => (rows p.flip B).smul_mem _ (row_mem _ _ _)

lemma extra_le_mutual (p : Pair n r) (B : Finset (Fin r)) :
    extra p B ≤ shared p.flip B := by
  intro x hx
  obtain ⟨φ,hφ,rfl⟩ := Submodule.mem_map.mp hx
  refine ⟨row_eval p B φ,?_⟩
  have he : evaluate (partialRow p B) φ = -evaluate (partialRow p Bᶜ) φ := by
    ext i
    change φ (partialRow p B i) = -(φ (partialRow p Bᶜ i))
    rw [eq_neg_iff_add_eq_zero,← map_add,partial_add]
    exact ((hull n).mem_dualAnnihilator φ).mp hφ _ (column_mem i)
  rw [he]
  exact (rows p.flip Bᶜ).neg_mem (row_eval p Bᶜ φ)

lemma rows_le (p : Pair n r) (B : Finset (Fin r)) : rows p B ≤ blockSpan p.flip B := by
  apply Submodule.span_le.mpr
  rintro v ⟨i,rfl⟩
  exact (blockSpan p.flip B).sum_mem fun k hk => (blockSpan p.flip B).smul_mem _
    (Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩)

lemma mutual_le (p : Pair n r) (B : Finset (Fin r)) :
    shared p B ≤ common p.flip B := inf_le_inf (rows_le _ _) (rows_le _ _)

lemma mutual_dim (p : Pair n r) (B : Finset (Fin r)) :
    finrank ℝ (shared p B) ≤ overlap p.flip B :=
  Submodule.finrank_mono (mutual_le _ _)

lemma extra_dim_le (p : Pair n r) (B : Finset (Fin r)) :
    finrank ℝ (extra p B) ≤ overlap p B :=
  (Submodule.finrank_mono (extra_le_mutual _ _)).trans (mutual_dim p.flip B)

theorem rank_upper (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n) :
    rowRank p B + rowRank p Bᶜ ≤ 3 + overlap p B + overlap p.flip B := by
  rw [rank_formula _ _ hn]
  exact Nat.add_le_add (Nat.add_le_add_left (extra_dim_le _ _) _) (mutual_dim _ _)

end RankCompetition.NR01.Transfer.Cuts
