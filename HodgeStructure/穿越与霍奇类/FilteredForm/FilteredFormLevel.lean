import FilteredFormPull

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)

theorem full_start {a : ℤ} (h : D.level a = ⊤) (t : T) : t ∈ graded D a := by
  obtain ⟨x,hx,rfl⟩ := D.covers t
  exact ⟨x,⟨hx,by rw [h]; exact Submodule.mem_top⟩,rfl⟩

theorem zero_end {a : ℤ} (h : D.level a = ⊥) (t : T) (ht : t ∈ graded D a) :
    t = 0 := by
  obtain ⟨x,⟨_,hx⟩,rfl⟩ := (member D).mp ht
  rw [h,Submodule.mem_bot] at hx
  rw [hx,map_zero]

theorem lift_pair {i : ℤ} {t u : T} (ht : t ∈ graded D i) (hu : u ∈ graded D (-i)) :
    ∃ x, ∃ y, (x ∈ D.carrier ∧ x ∈ D.level i) ∧
      (y ∈ D.carrier ∧ y ∈ D.level (-i)) ∧ D.proj x = t ∧ D.proj y = u := by
  obtain ⟨x,hx,hxt⟩ := (member D).mp ht
  obtain ⟨y,hy,hyu⟩ := (member D).mp hu
  exact ⟨x,y,hx,hy,hxt,hyu⟩

end FilteredForm
