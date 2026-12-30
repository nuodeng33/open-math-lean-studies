module

public import LogRank.BracketLabel
public import LogRank.EchoCone

/-! A support intersection has a large quadrant. Only the signs change,
so the two directions remain in their original subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

open LogRank.Bracket
variable [Fintype Y]

theorem side_mass (hv : v ∈ W) (hh : Fintype.card Y ≤ s*(A ∩ locus v).card) :
    ∃ u ∈ W, region u ⊆ locus v ∧ Fintype.card Y ≤ 2*s*(A ∩ region u).card := by
  have h (v : Y → ℝ) : region v ⊆ locus v :=
    fun _ hy => mem_filter.mpr ⟨mem_univ _,(in_region.mp hy).ne'⟩
  have hs : A ∩ locus v ⊆ (A ∩ region v) ∪ (A ∩ region (-v)) := by
    intro y hy
    obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
    rcases lt_or_gt_of_ne (mem_filter.mp hy₂).2 with h₁ | h₁
    · exact mem_union_right _ (mem_inter.mpr ⟨hy₁,in_region.mpr (by simpa using h₁)⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨hy₁,in_region.mpr h₁⟩)
  have ht := hh.trans (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le ..)))
  by_cases hu : Fintype.card Y ≤ 2*s*(A ∩ region v).card
  · exact ⟨_,hv,h v,hu⟩
  refine ⟨_,W.neg_mem hv,?_,?_⟩
  · simpa [locus] using h (-v)
  rw [mul_add] at ht
  rw [mul_assoc] at hu ⊢
  omega

theorem quadrant (hv : v ∈ W) (hw : w ∈ W) (hh : Fintype.card Y ≤ s*(locus (v*w)).card) :
    ∃ u ∈ W, ∃ z ∈ W, region u ∩ region z ⊆ locus (v*w) ∧
      Fintype.card Y ≤ 4*s*(region u ∩ region z).card := by
  have he : locus (v*w) = locus v ∩ locus w := by
    ext y
    simp [locus]
  rw [he] at hh ⊢
  obtain ⟨z,hz,h₁,h₂⟩ := side_mass hw hh
  rw [inter_comm] at h₂
  obtain ⟨u,hu,h₃,h₄⟩ := side_mass hv h₂
  rw [inter_comm,← mul_assoc] at h₄
  exact ⟨_,hu,_,hz,inter_subset_inter h₃ h₁,h₄⟩

end LogRank.Braid
