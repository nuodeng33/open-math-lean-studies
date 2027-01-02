import RowParityBlock

namespace RowParity

open Finset
open scoped Classical

variable {κ : Type*} {F : Finset (Finset κ)} {s : Finset κ}

theorem missed_pairs (h : ∀ b ∈ F, ¬ b ⊆ s) : Paired (bits F) univ s := by
  have hk : ∀ b : ↥F, ∃ j : ↥b.val, j.val ∉ s := by
    intro b
    by_contra he
    exact h b.val b.property (fun j hj => by_contra fun hm => he ⟨⟨j,hj⟩,hm⟩)
  choose k hmiss using hk
  refine ⟨fun r => ⟨r.1,flipAt (k r.1) r.2⟩, ?_⟩
  rintro ⟨b,x⟩ _
  refine ⟨mem_univ _,?_,?_,?_⟩
  · exact congrArg (Sigma.mk b) (twice_flip (k b) x)
  · intro e
    exact flipped (k b) x (eq_of_heq (Sigma.mk.inj e).2)
  · intro j hj
    by_cases hb : j ∈ b.val
    · have hne : (⟨j,hb⟩ : ↥b.val) ≠ k b := by
        intro eq
        apply hmiss b
        rw [←eq]
        exact hj
      simp only [bits,dite_eq_left hb]
      exact keep_far hne x
    · simp [bits,hb]

end RowParity
