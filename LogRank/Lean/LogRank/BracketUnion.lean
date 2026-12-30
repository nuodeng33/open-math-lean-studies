module

public import LogRank.BracketRun

/-! Use the same exceptional set of row tuples for every word
and every member of the family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype X] [Fintype Y]

def reserve (r s t : ℕ) := 2*s * rate r^t

def countCost (r s k t : ℕ) := amount r s k * 2^t * bill r (2*s) t

theorem common (hc : Stable f d a) (hr : (bitMatrix f).rank ≤ r)
    {D : Finset (Finset Y)} (hd : D.card ≤ amount r s k)
    (hb : ∀ A ∈ D, Fintype.card Y ≤ 2*s*A.card) (t : ℕ) :
    ∃ B : Finset (Fin t → X),
      B.card * (bitMatrix f).rank^a ≤ countCost r s k t * Fintype.card X^t ∧
      ∀ l ∉ B, ∀ A ∈ D, ∀ w : Fin t → Bool, Fintype.card Y ≤
        reserve r s t * (fiber f A l w).card := by
  let T := D ×ˢ (univ : Finset (Fin t → Bool))
  let F := fun p : Finset Y × (Fin t → Bool) => fails f p.1 p.2 (reserve r s t)
  refine ⟨T.biUnion F,?_,?_⟩
  · have hh (p) (hp : p ∈ T) :
        (F p).card * (bitMatrix f).rank^a ≤ bill r (2*s) t * Fintype.card X^t :=
      single hc hr (hb p.1 (mem_product.mp hp).1) p.2
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    apply (sum_le_sum hh).trans
    rw [sum_const,smul_eq_mul,← mul_assoc,countCost]
    have hT : T.card ≤ amount r s k * 2^t := by
      unfold T
      rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      exact Nat.mul_le_mul_right _ hd
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT)
  intro l hl A hA w
  by_contra! h
  exact hl (mem_biUnion.mpr ⟨(A,w),mem_product.mpr ⟨hA,mem_univ _⟩,
    mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end LogRank.Bracket
