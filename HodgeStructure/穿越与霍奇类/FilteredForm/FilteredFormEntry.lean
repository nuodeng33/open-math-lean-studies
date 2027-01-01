import FilteredFormTotal

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)
variable {J I : Type*} [Fintype I] {b : Module.Basis J 𝕜 T} {w : J → ℤ}

theorem rises (hb : Adapted D b w) (ho : Opposite D)
    (hs : Function.Surjective D.form)
    {r : (I → E) → (I → E) → 𝕜} (hr : Raises D r)
    {A : Matrix (I → J) (I → J) 𝕜} (ha : ReadsWords D b r A)
    (i j : I → J) (hn : A i j ≠ 0) : wt w j < wt w i := by
  by_contra! h
  obtain ⟨x,hx,xl,xp⟩ := tuple_first D hb j
  obtain ⟨y,hy,yl,yp⟩ := tuple_second D hb ho hs i
  exact hn (ha i j x y hx hy xp yp (hr x y _ _ xl yl (weight_sum w h)))

end FilteredForm
