import FilteredFormStrict

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)

theorem steps {R : E →ₗ[𝕜] E} {S : Module.End 𝕜 T}
    (ho : Opposite D) (hr : Strict D R) (hs : Reads D R S)
    {i : ℤ} {t : T} (ht : t ∈ graded D i) (m : ℕ) :
    (S^m) t ∈ graded D (i+(m:ℤ)) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ',mul_apply_eq_comp,Int.natCast_succ,← add_assoc]
    exact descends D ho hr hs ih

theorem power_zero {R : E →ₗ[𝕜] E} {S : Module.End 𝕜 T}
    (ho : Opposite D) (hr : Strict D R) (hs : Reads D R S)
    (i : ℤ) (m : ℕ) (low : D.level i = ⊤) (high : D.level (i+(m:ℤ)) = ⊥) :
    S^m = 0 := by
  apply LinearMap.ext
  intro t
  exact zero_end D high _ (steps D ho hr hs (full_start D low t) m)

end FilteredForm
