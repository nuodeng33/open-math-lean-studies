import RowParityAllOnes

namespace RowParity

open Finset
open scoped Classical

variable {κ : Type*} {F : Finset (Finset κ)} {s : Finset κ}

variable {K : Finset κ → Prop}
def Hereditary (K : Finset κ → Prop) : Prop :=
  ∀ s, K s → ∀ t, t ⊆ s → K t

def MinimalMiss (K : Finset κ → Prop) (b : Finset κ) : Prop :=
  ¬K b ∧ ∀ t, t ⊂ b → K t

theorem contains_miss (h : ¬K s) : ∃ b ⊆ s, MinimalMiss K b := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ht : ∀ t, t ⊂ s → K t
    · exact ⟨s,Subset.rfl,h,ht⟩
    push Not at ht
    obtain ⟨t,hts,he⟩ := ht
    obtain ⟨v,hvt,hv⟩ := ih _ hts he
    exact ⟨v,Finset.Subset.trans hvt hts.1,hv⟩

variable [Fintype κ]

noncomputable def forbiddenList (K : Finset κ → Prop) :=
  Finset.univ.powerset.filter (MinimalMiss K)

theorem in_forbidden {b : Finset κ} : b ∈ forbiddenList K ↔ MinimalMiss K b := by
  simp [forbiddenList]

theorem minimal_list (K : Finset κ → Prop) : MinimalBlocks (forbiddenList K) := by
  intro a ha b hb h
  by_contra e
  exact (in_forbidden.mp ha).1 ((in_forbidden.mp hb).2 a ⟨h,fun h' => e (Subset.antisymm h h')⟩)

end RowParity
