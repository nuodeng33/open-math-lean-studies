import FilteredFormProduct

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable {J I : Type*} [Fintype I]

theorem wt_range {w : J → ℤ} {l h : ℤ} (hl : ∀ j, l ≤ w j) (hh : ∀ j, w j ≤ h)
    (i : I → J) :
    (Fintype.card I : ℤ)*l ≤ wt w i ∧ wt w i ≤ (Fintype.card I : ℤ)*h := by
  have hlo : ∑ _k : I, l ≤ ∑ k : I, w (i k) := Finset.sum_le_sum fun k _ => hl (i k)
  have hhi : ∑ k : I, w (i k) ≤ ∑ _k : I, h := Finset.sum_le_sum fun k _ => hh (i k)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hlo hhi
  exact ⟨hlo,hhi⟩

end FilteredForm
