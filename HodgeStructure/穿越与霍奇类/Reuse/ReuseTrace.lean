import WindowTrace

open Module
noncomputable section
namespace Reuse

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]


theorem keeps {T : End K V} {v : V} (h : T v = v) (n : ℕ) :
    (T^n) v = v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_apply_eq_comp,h,ih]

theorem not_nil {T : End K V} {v : V} (h : T v = v) (hv : v ≠ 0) :
    ¬ IsNilpotent T := by
  rintro ⟨n, hn⟩
  have w := keeps h n
  rw [hn,LinearMap.zero_apply] at w
  exact hv w.symm

theorem detected [FiniteDimensional K V] [IsAlgClosed K] [CharZero K]
    {T : End K V} {v : V} (h : T v = v) (hv : v ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ finrank K V ∧ LinearMap.trace K V (T^n) ≠ 0 := by
  obtain ⟨j,hj,hne⟩ := OrderWindow.trace_window (not_nil h hv) (by decide : 0 < 1)
  have ha := OrderWindow.card_bound T
  exact ⟨1+j,by omega,by omega,hne⟩

end Reuse
end
