module

public import Packing.Differences

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset

variable {A : Finset ℕ} {x y a b : ℕ}

lemma first_singleton (A : Finset ℕ) (x y b : ℕ) :
    ((pairs A x y).filter fun p => p.1=b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨p,q⟩ hp ⟨u,v⟩ hu
  obtain ⟨f,e⟩ := mem_filter.mp hp
  obtain ⟨g,d⟩ := mem_filter.mp hu
  have e₁ := (pair_mem.mp f).2.2
  have e₂ := (pair_mem.mp g).2.2
  simp only [Prod.mk.injEq] at *
  omega

lemma second_singleton (A : Finset ℕ) (x y a : ℕ) :
    ((pairs A x y).filter fun p => p.2=a).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨p,q⟩ hp ⟨u,v⟩ hu
  obtain ⟨f,e⟩ := mem_filter.mp hp
  obtain ⟨g,d⟩ := mem_filter.mp hu
  have e₁ := (pair_mem.mp f).2.2
  have e₂ := (pair_mem.mp g).2.2
  simp only [Prod.mk.injEq] at *
  omega

/-- For a fixed nonzero difference, choosing one ordered pair rules out
at most three pairs including itself. -/
lemma deletion (h : (a,b) ∈ pairs A x y) :
    (pairs A x y).card ≤ (pairs (A \ {a,b}) x y).card + 3 := by
  let P := pairs A x y
  let F := P.filter fun p => p.1=b
  let G := P.filter fun p => p.2=a
  let Q := pairs (A \ {a,b}) x y
  have pivot : a+x=b+y := (pair_mem.mp h).2.2
  have sub : P ⊆ Q ∪ {(a,b)} ∪ F ∪ G := by
    rintro ⟨c,d⟩ mem
    have fd := pair_mem.mp mem
    by_cases cb : c=b
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,cb⟩))
    by_cases da : d=a
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,da⟩)
    apply mem_union_left
    apply mem_union_left
    simp only [mem_union,mem_singleton,Prod.mk.injEq,Q,pair_mem,mem_sdiff,mem_insert] at *
    grind
  have one : F.card ≤ 1 := first_singleton ..
  have two : G.card ≤ 1 := second_singleton ..
  have h₀ := Finset.card_le_card sub
  have h₁ := Finset.card_union_le Q {(a,b)}
  have h₂ := Finset.card_union_le (Q ∪ {(a,b)}) F
  have h₃ := Finset.card_union_le (Q ∪ {(a,b)} ∪ F) G
  rw [Finset.card_singleton] at h₁
  change P.card ≤ Q.card+3
  omega

end
end MultiplicationBudget.Packing
