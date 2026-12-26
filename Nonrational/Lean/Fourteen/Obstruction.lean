module

public import Fourteen.Rigidity
public import Fourteen.Rational
public import Mathlib.Tactic.NormNum.Irrational

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen

/-- The actual value follows from the quadratic and positivity. -/
theorem Anchors.forced_value {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Anchors p L) (hs : Seven p) :
    2 * ratio p L + 1 = Real.sqrt 5 := by
  obtain ⟨hx, he⟩ := h.rigidity hs
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5 : ℝ)
  nlinarith

theorem forced_value {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L) :
    2 * ratio p L + 1 = Real.sqrt 5 :=
  h.anchors.forced_value h.seven

theorem irrational_ratio {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L) :
    Irrational (ratio p L) := by
  rintro ⟨q, hq⟩
  have hi : Irrational (Real.sqrt 5) := by norm_num
  apply hi
  refine ⟨2 * q + 1, ?_⟩
  rw [← forced_value h, ← hq]
  norm_num

/-- The supporting forms have arbitrary real coefficients. Rationality
of the homogeneous vertex vectors alone suffices for a contradiction. -/
theorem no_rational : ¬ RationalModel := by
  rintro ⟨p, L, h, hr⟩
  exact irrational_ratio h (rat_ratio p L h hr)

end Fourteen
