import IntegralSelection

namespace IntegralLoops

variable {Γ : Type} [Group Γ] {G : ℕ → Type} [∀ n, Group (G n)]
variable (S : System Γ G)
variable {A : Type} [AddCommMonoid A]

def pairArray (t : Table) : Fin 14 → Reader × Reader :=
  fun i => (proj t (evenCol i), proj t (oddCol i))

def words : Finset (Finset (Fin 14)) := (Finset.univ : Finset (Fin 14)).powersetCard 11

theorem containsActive : active ∈ words :=
  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,activeSize⟩

/-- This applies to the expansion in normalized alternating tensors.
    It only uses the vanishing of a word containing a zero pair. -/
theorem onlyTerm (v : Fin 22 → Reader) :
    ∃ g, g ∈ S.ker ∧
      ∀ (term : Finset (Fin 14) → (Fin 14 → Reader × Reader) → A),
      (∀ s w i, i ∈ s → w i = (0,0) → term s w = 0) →
      ∑ s ∈ words, term s (pairArray (S.b g)) = term active (activePair v) := by
  obtain ⟨g,hg,h1,h2⟩ := oneLoop S v
  refine ⟨g,hg,?_⟩
  intro term hz
  rw [Finset.sum_eq_single_of_mem active containsActive]
  · exact congrArg (term active) (funext h1)
  · intro s hs hne
    obtain ⟨i,hi,he,ho⟩ := h2 s (Finset.mem_powersetCard.mp hs).2 hne
    apply hz _ _ i hi
    simp [pairArray, he, ho]

theorem nonzeroOutput (v : Fin 22 → Reader)
    (term : Finset (Fin 14) → (Fin 14 → Reader × Reader) → A)
    (hz : ∀ s w i, i ∈ s → w i = (0,0) → term s w = 0)
    (ht : term active (activePair v) ≠ 0) :
    ∃ g, g ∈ S.ker ∧ ∑ s ∈ words, term s (pairArray (S.b g)) ≠ 0 := by
  obtain ⟨g,hg,h⟩ := onlyTerm (A := A) S v
  exact ⟨g,hg,by rw [h term hz]; exact ht⟩

end IntegralLoops
