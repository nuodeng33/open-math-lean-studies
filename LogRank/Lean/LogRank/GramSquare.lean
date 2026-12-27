module

public import LogRank.GeneratorProtocol

/-!
For a real Gram matrix, the space of columns of its entrywise
square contains all products of its columns. The distinction
between a Gram matrix and a general factorization matters here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BinaryGrowth

open ProductGrowth Paired Matrix Masking
variable {X I : Type} [Fintype X] [Fintype I]

def gram (a : I → X → ℝ) : Matrix X X ℝ := Matrix.of (blend a a)

theorem gram_space (a : I → X → ℝ) : space (gram a) = family a := by
  let M := Matrix.of a
  have ht : gram a = Mᵀ*M := by
    ext x y
    simp only [gram,M,blend,Matrix.mul_apply,of_apply,transpose_apply]
  have hh : dim (space (gram a)) = dim (family a) := by
    rw [space_rank,ht,rank_transpose_mul_self,← finrank_span_range_row]
    rfl
  apply Submodule.eq_of_le_of_finrank_le _ hh.ge
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact blend_mem a a x

theorem gram_square (a : I → X → ℝ) :
    space (times (gram a) (gram a)) = space (gram a)*space (gram a) := by
  have hh : times (gram a) (gram a) = gram (pairs a a) := by
    ext x y
    exact (blend_product a a a a x y).symm
  rw [hh,gram_space,gram_space,pairs_span]

omit [Fintype X] in
theorem gram_defect {M L : Matrix X X ℝ} {a : I → X → ℝ}
    (h : M - L = gram a ∨ L - M = gram a) :
    times (gram a) (gram a) = times M M - (times M L + times L M - times L L) := by
  rcases h with h|h <;> rw [← h] <;> ext x y <;>
    simp only [times,of_apply,Matrix.add_apply,Matrix.sub_apply] <;> ring

omit [Fintype X] in
theorem split_gram {M L : Matrix X X ℝ} {a : I → X → ℝ}
    (h : M - L = gram a ∨ L - M = gram a) :
    space M ⊔ space L = space (gram a) ⊔ space L := by
  have hd (A B : Matrix X X ℝ) : space A ≤ space (A-B) ⊔ space B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact Submodule.mem_sup.mpr ⟨(A-B).col y,Submodule.subset_span (Set.mem_range_self _),
      B.col y,Submodule.subset_span (Set.mem_range_self _),funext fun x => sub_add_cancel _ _⟩
  have he (A B : Matrix X X ℝ) : space (A-B) ≤ space A ⊔ space B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left
      (show A.col y ∈ space A from Submodule.subset_span (Set.mem_range_self _)))
      (Submodule.mem_sup_right
      (show B.col y ∈ space B from Submodule.subset_span (Set.mem_range_self _)))
  rcases h with h|h
  · rw [← h]
    exact le_antisymm (sup_le (hd _ _) le_sup_right) (sup_le (he _ _) le_sup_right)
  rw [← h]
  apply le_antisymm _ (sup_le ((he _ _).trans_eq (sup_comm _ _)) le_sup_right)
  apply sup_le _ le_sup_right
  have hm := he L (L-M)
  rw [sub_sub_cancel] at hm
  exact hm.trans_eq (sup_comm _ _)

end LogRank.BinaryGrowth
