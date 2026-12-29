module

public import LogRank.WeaveCount

/-! Mixed tensor words record the four pairings of the two lists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype Z] [DecidableEq Z] {A B : Finset Z}
variable [Fintype I]

def word (u v : I → ℝ) (A : Finset Z) (p : Z → I) : ℝ :=
  ∏ j, (if j ∈ A then u else v) (p j)

def packet (Z : Type) [Fintype Z] [DecidableEq Z] (u v : I → ℝ) (m : ℕ) : (Z → I) → ℝ :=
  ∑ A ∈ powersetCard m (univ : Finset Z), word u v A

theorem word_dot (u v w z : I → ℝ) (A B : Finset Z) :
    word u v A ⬝ᵥ word w z B =
      (u ⬝ᵥ w)^(A ∩ B).card * (u ⬝ᵥ z)^(A \ B).card *
        ((v ⬝ᵥ w)^(Aᶜ ∩ B).card * (v ⬝ᵥ z)^(Aᶜ \ B).card) := by
  have he : word u v A ⬝ᵥ word w z B =
      ∏ j, (if j ∈ A then u else v) ⬝ᵥ (if j ∈ B then w else z) := by
    simp only [word,dotProduct,← prod_mul_distrib,Fintype.prod_sum]
  rw [he,← prod_inter_mul_prod_sdiff univ A,univ_inter,← compl_eq_univ_sdiff,
      ← prod_inter_mul_prod_sdiff A B,← prod_inter_mul_prod_sdiff Aᶜ B]
  have h₁ : (∏ j ∈ A ∩ B, (if j ∈ A then u else v) ⬝ᵥ (if j ∈ B then w else z)) =
      ∏ _ ∈ A ∩ B, u ⬝ᵥ w := by
    apply prod_congr rfl
    intro j h
    simp [(mem_inter.mp h).1,(mem_inter.mp h).2]
  have h₂ : (∏ j ∈ A \ B, (if j ∈ A then u else v) ⬝ᵥ (if j ∈ B then w else z)) =
      ∏ _ ∈ A \ B, u ⬝ᵥ z := by
    apply prod_congr rfl
    intro j h
    simp [(mem_sdiff.mp h).1,(mem_sdiff.mp h).2]
  have h₃ : (∏ j ∈ Aᶜ ∩ B, (if j ∈ A then u else v) ⬝ᵥ (if j ∈ B then w else z)) =
      ∏ _ ∈ Aᶜ ∩ B, v ⬝ᵥ w := by
    apply prod_congr rfl
    intro j h
    simp [mem_compl.mp (mem_inter.mp h).1,(mem_inter.mp h).2]
  have h₄ : (∏ j ∈ Aᶜ \ B, (if j ∈ A then u else v) ⬝ᵥ (if j ∈ B then w else z)) =
      ∏ _ ∈ Aᶜ \ B, v ⬝ᵥ z := by
    apply prod_congr rfl
    intro j h
    simp [mem_compl.mp (mem_sdiff.mp h).1,(mem_sdiff.mp h).2]
  rw [h₁,h₂,h₃,h₄,prod_const,prod_const,prod_const,prod_const]

end LogRank.Weave
