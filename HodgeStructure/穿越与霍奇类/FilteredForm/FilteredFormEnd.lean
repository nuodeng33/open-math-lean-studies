import FilteredFormChain

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable {J I : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem deadline {w : J → ℤ} {l h : ℤ} (hl : ∀ j, l ≤ w j) (hh : ∀ j, w j ≤ h)
    (A : Matrix (I → J) (I → J) 𝕜)
    (ha : ∀ i j, A i j ≠ 0 → wt w j < wt w i)
    (m : ℕ) (hm : (Fintype.card I : ℤ)*(h-l) < (m:ℤ)) : A^m = 0 := by
  ext i j
  change (A^m) i j = 0
  by_contra hx
  have e := height ha m i j hx
  have x := (wt_range hl hh j).1
  have y := (wt_range hl hh i).2
  rw [mul_sub] at hm
  omega

end FilteredForm
