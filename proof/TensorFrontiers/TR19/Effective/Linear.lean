module

public import TensorFrontiers.TR19.Effective.Output

/-! A linear certificate for formats with a known reciprocal integer square. -/

@[expose] public section
set_option autoImplicit false
open Polynomial

namespace TensorFrontiers.TR19.Effective

/-- The polynomial is mX - 1. The strict rational interval straddles its unique root. -/
def linear (m : ℕ) : Output :=
  ⟨[-1,m], 1 / (2*m : ℚ), 2 / (m : ℚ)⟩

theorem linear_correct {m : ℕ} (hm : 0 < m) :
    (linear m).Identifies ((1 / Real.sqrt (m : ℝ)) ^ 2) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hval (s : ℝ) :
      (decode (linear m).coefficients).eval₂ (Int.castRingHom ℝ) s =
        s * (m : ℝ) - 1 := by
    simp [linear,decode,eval₂_mul,eval₂_add,sub_eq_add_neg]
  have hne : decode (linear m).coefficients ≠ 0 := by
    intro h
    have hz := hval 0
    rw [h] at hz
    norm_num at hz
  rw [div_pow,one_pow,Real.sq_sqrt hp.le]
  have hl : ((linear m).lower : ℝ) < 1 / m := by
    simp only [linear]
    push_cast
    apply one_div_lt_one_div_of_lt hp
    linarith
  have hu : 1 / (m : ℝ) < (linear m).upper := by
    simp only [linear]
    push_cast
    exact (div_lt_div_iff_of_pos_right hp).mpr (by norm_num)
  refine ⟨hne,by change 0 < 1 / (2*m : ℚ); positivity,hl,hu,fun s => ?_⟩
  unfold Output.Contains
  rw [hval, sub_eq_zero, ← eq_div_iff hp.ne']
  exact and_iff_right_of_imp fun he => he.symm ▸ ⟨hl.le,hu.le⟩

theorem Output.sharp {d : ℕ} {n : Fin d → ℕ} {o : Output}
    (h : o.Identifies (tau n ^ 2)) (hn : ∀ i, 0 < n i) {s : ℝ} (hs : o.Contains s) :
    IsLeast ((fun T => spectral n T / Real.sqrt (frobSq n T)) '' {T : Tensor n | T ≠ 0})
      (Real.sqrt s) ∧
    IsGreatest {c : ℝ | ∀ T : Tensor n, c * Real.sqrt (frobSq n T) ≤ spectral n T}
      (Real.sqrt s) ∧
    ∃ T : Tensor n, frobSq n T = 1 ∧ spectral n T = Real.sqrt s := by
  rw [(h.2.2.2.2 _).mp hs, Real.sqrt_sq (tau_pos n hn).le]
  exact ⟨tau_isLeast n hn, tau_isGreatest n hn, tau_attained n hn⟩

end TensorFrontiers.TR19.Effective
