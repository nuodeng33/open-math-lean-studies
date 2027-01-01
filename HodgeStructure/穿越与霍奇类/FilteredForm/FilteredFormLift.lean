import FilteredFormVertex

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)
variable {J : Type*} {b : Module.Basis J 𝕜 T} {w : J → ℤ}

theorem lift_first (hb : Adapted D b w) (j : J) :
    ∃ x ∈ D.carrier, x ∈ D.level (w j) ∧ D.proj x = b j := by
  obtain ⟨x,⟨hs,hx⟩,he⟩ := (member D).mp (hb.enters j)
  exact ⟨x,hs,hx,he⟩

theorem lift_second (hb : Adapted D b w) (ho : Opposite D)
    (surj : Function.Surjective D.form) (j : J) :
    ∃ y ∈ D.carrier, y ∈ D.level (-w j) ∧ D.form (D.proj y) = b.coord j := by
  obtain ⟨v,hv⟩ := surj (b.coord j)
  obtain ⟨y,⟨hs,hy⟩,he⟩ := (member D).mp (dual_level D hb ho hv)
  exact ⟨y,hs,hy,he ▸ hv⟩

end FilteredForm
