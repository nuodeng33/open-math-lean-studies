import FilteredFormIteration

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)

theorem against {R : E →ₗ[𝕜] E} {S : Module.End 𝕜 T}
    (ho : Opposite D) (hr : Strict D R) (hs : Reads D R S)
    (i : ℤ) (m : ℕ) (low : D.level i = ⊤) (high : D.level (i+(m:ℤ)) = ⊥)
    {c : 𝕜} (hc : c ≠ 0) {t : T} (he : S t = c • t) : t = 0 := by
  have h : ∀ j : ℕ, (S^j) t = c^j • t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,he,smul_smul,← pow_succ]
  have hz := h m
  rw [power_zero D ho hr hs i m low high] at hz
  exact (smul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ hc)

end FilteredForm
