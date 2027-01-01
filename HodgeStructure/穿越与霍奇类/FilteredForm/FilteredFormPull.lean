import FilteredFormSplit

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)

def graded (i : ℤ) : Submodule 𝕜 T := (D.carrier ⊓ D.level i).map D.proj

theorem member {t : T} {i : ℤ} : t ∈ graded D i ↔
    ∃ x, (x ∈ D.carrier ∧ x ∈ D.level i) ∧ D.proj x = t := Iff.rfl

theorem upper_lift {t : T} (i : ℤ)
    (h : ∀ u ∈ graded D (-i), D.form t u = 0) : t ∈ graded D (i+1) := by
  obtain ⟨x,hx,rfl⟩ := D.covers t
  have hs : ∀ y ∈ D.carrier ⊓ D.level (-i), D.pair x y = 0 := by
    intro y hy
    rw [D.on_carrier _ hx _ hy.1]
    exact h _ ⟨y,hy,rfl⟩
  obtain ⟨z,hz,hf,e⟩ := representatives D hx hs
  exact ⟨z,⟨hz,D.separated _ _ hf⟩,e⟩

end FilteredForm
