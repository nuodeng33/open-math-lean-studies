import TwinRowsZero

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P : Type*} [Fintype P] (c : P → J) (r : J → ℕ)

theorem sockets (j : J) (h : (fibre c j).card ≤ r j * 2) :
    Nonempty ({p // c p = j} ↪ Fin (r j) × Bool) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Fintype.card_subtype,fibre] using h

abbrev Room := (Σ j, Fin (r j))

theorem allocate (h : ∀ j, (fibre c j).card ≤ r j * 2) :
    ∃ f : P → Room r × Bool, Injective f ∧ ∀ p, (f p).1.1 = c p := by
  let e (j : J) := Classical.choice (sockets c r j (h j))
  let E : (Σ j, {p // c p = j}) ↪ Σ j, Fin (r j) × Bool :=
    Embedding.sigmaMap (Embedding.refl J) e
  let g : (Σ j, Fin (r j) × Bool) → Room r × Bool :=
    fun p => (⟨p.1,p.2.1⟩,p.2.2)
  have hg : Injective g := by
    rintro ⟨j,u,b⟩ ⟨l,v,d⟩ h
    simp [g] at h
    obtain ⟨⟨rfl,hv⟩,rfl⟩ := h
    cases hv
    rfl
  exact ⟨g ∘ E ∘ (Equiv.sigmaFiberEquiv c).symm, hg.comp
    (E.injective.comp (Equiv.sigmaFiberEquiv c).symm.injective),fun _ => rfl⟩

end TwinRows
