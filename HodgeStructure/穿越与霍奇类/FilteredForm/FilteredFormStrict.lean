import FilteredFormDescend

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)

theorem descends {R : E →ₗ[𝕜] E} {S : T →ₗ[𝕜] T}
    (ho : Opposite D) (hr : Strict D R) (hs : Reads D R S)
    {j : ℤ} {t : T} (ht : t ∈ graded D j) :
    S t ∈ graded D (j+1) :=
  upper_lift D j (fun _ hu => test_zero D ho hr hs ht hu)

theorem exact_test {i : ℤ} {t : T} (ho : Opposite D) :
    t ∈ graded D (i+1) ↔ ∀ u ∈ graded D (-i), D.form t u = 0 := by
  refine ⟨?_,upper_lift D i⟩
  intro ht u hu
  obtain ⟨x,hx,rfl⟩ := (member D).mp ht
  obtain ⟨y,hy,rfl⟩ := (member D).mp hu
  rw [← D.on_carrier _ hx.1 _ hy.1]
  exact ho _ _ hx.2 _ hy.2

end FilteredForm
