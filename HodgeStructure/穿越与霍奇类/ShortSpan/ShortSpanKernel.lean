import ShortSpanBox

namespace ShortSpan

open Module

variable {I J : Type*} [Fintype I] [Fintype J] {A : J → I → ℤ} {N h : ℕ}

theorem box_bound (ha : ∀ j, limited h (A j)) :
    (N + 1) ^ Fintype.card I ≤
      (2 * (Fintype.card I * h * N) + 1) ^ finrank ℚ (rows A) *
      (N + 1) ^ finrank ℚ (short A N) := by
  classical
  obtain ⟨s,hs,hr⟩ := select_rows (fun j => form (A j))
  obtain ⟨t,ht,hc⟩ := select_columns (short A N)
  change s.card ≤ finrank ℚ (rows A) at hs
  have hle := Fintype.card_le_of_injective _ (decode ha hr hc)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] at hle
  apply hle.trans
  gcongr

noncomputable def gap (A : J → I → ℤ) (N : ℕ) := finrank ℚ (full A) - finrank ℚ (short A N)

omit [Fintype J] in
theorem smaller (A : J → I → ℤ) (N : ℕ) : finrank ℚ (short A N) ≤ finrank ℚ (full A) :=
  Submodule.finrank_mono inside

end ShortSpan
