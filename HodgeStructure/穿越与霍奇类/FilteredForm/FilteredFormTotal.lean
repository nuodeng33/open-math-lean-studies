import FilteredFormTuple

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)
variable {J I : Type*} {b : Module.Basis J 𝕜 T} {w : J → ℤ}

theorem tuple_second (hb : Adapted D b w) (ho : Opposite D)
    (hs : Function.Surjective D.form) (j : I → J) :
    ∃ y : I → E, (∀ k, y k ∈ D.carrier) ∧ (∀ k, y k ∈ D.level (-w (j k))) ∧
      ∀ k, D.form (D.proj (y k)) = b.coord (j k) := by
  choose y hy hu using (fun k => lift_second D hb ho hs (j k))
  exact ⟨y,hy,fun k => (hu k).1,fun k => (hu k).2⟩

theorem weight_sum [Fintype I] (w : J → ℤ) {i j : I → J} (h : wt w i ≤ wt w j) :
    0 ≤ (∑ k, w (j k)) + ∑ k, -w (i k) := by
  rw [Finset.sum_neg_distrib,← sub_eq_add_neg]
  exact sub_nonneg.mpr h

end FilteredForm
