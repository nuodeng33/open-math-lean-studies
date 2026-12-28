import StructureCompetition.Transition45.Transition

/-! A coincidence of two different labels of the same site can occur only
on a mixed fold. If such a coincidence forces visibility of, and equality
with, the contact label, it already produces a cross-site coincidence. -/
namespace MF25.SameFold
open StructureCompetition.Transition45
noncomputable section

theorem labels_glue {P X S : Type*} (σ : Signs) (q : P) (b : ∀ i, Tag i → P → X)
    (m : P × X → S)
    (h : ∀ j : Fin 3, included σ (mixed j) →
      m (q,b (mixed j) false q) = m (q,b (mixed j) true q) →
      σ 0 = true ∧ m (q,b contactSite () q) = m (q,b (mixed j) false q)) :
    ∀ i k : Index σ, i ≠ k → i.val.1 = k.val.1 →
      observe σ b m i q = observe σ b m k q →
      ∃ d : Index σ, i.val.1 ≠ d.val.1 ∧ observe σ b m i q = observe σ b m d q := by
  rintro ⟨⟨a,u⟩,hu⟩ ⟨⟨a',v⟩,hv⟩ hi he eq
  change a = a' at he
  subst a'
  cases a with
  | inl j =>
    change Unit at u v
    cases u
    cases v
    exact (hi rfl).elim
  | inr j =>
    change Bool at u v
    change m (q,b (mixed j) u q) = m (q,b (mixed j) v q) at eq
    have diff : mixed j ≠ contactSite := by simp [mixed,contactSite]
    cases u <;> cases v
    · exact (hi rfl).elim
    · obtain ⟨vis,same⟩ := h j hu eq
      exact ⟨⟨⟨contactSite,()⟩,vis⟩,diff,same.symm⟩
    · obtain ⟨vis,same⟩ := h j hu eq.symm
      exact ⟨⟨⟨contactSite,()⟩,vis⟩,diff,eq.trans same.symm⟩
    exact (hi rfl).elim

#print axioms labels_glue
end
end MF25.SameFold
