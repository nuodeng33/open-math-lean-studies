import FilteredFormEnd

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)
variable {J I : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {b : Module.Basis J 𝕜 T} {w : J → ℤ}

theorem words (hb : Adapted D b w) (ho : Opposite D)
    (hs : Function.Surjective D.form)
    {r : (I → E) → (I → E) → 𝕜} (hr : Raises D r)
    {A : Matrix (I → J) (I → J) 𝕜} (ha : ReadsWords D b r A)
    {l h : ℤ} (hl : ∀ j, l ≤ w j) (hh : ∀ j, w j ≤ h)
    (m : ℕ) (hm : (Fintype.card I : ℤ)*(h-l) < (m:ℤ)) : A^m = 0 :=
  deadline hl hh A (rises D hb ho hs hr ha) m hm

theorem tensor_nilpotent (hb : Adapted D b w) (ho : Opposite D)
    (hs : Function.Surjective D.form)
    {r : (I → E) → (I → E) → 𝕜} (hr : Raises D r)
    {A : Matrix (I → J) (I → J) 𝕜} (ha : ReadsWords D b r A) :
    IsNilpotent A := by
  obtain ⟨l,hl⟩ := (Set.finite_range w).bddBelow
  obtain ⟨h,hh⟩ := (Set.finite_range w).bddAbove
  refine ⟨((Fintype.card I : ℤ)*(h-l)).toNat+1,?_⟩
  exact words D hb ho hs hr ha (l := l) (h := h) (fun j => hl ⟨j,rfl⟩)
    (fun j => hh ⟨j,rfl⟩) _ (by omega)

end FilteredForm
