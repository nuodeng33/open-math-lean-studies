import CubicGate
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace CubicReturn

def peakTest (b : ℝ) : Prop := ∃ c d : ℝ, ∀ t : ℝ,
  (1 + (3*b)*t + c*t^2 + d*t^3)^2 ≤ (1+t^2)^3

theorem peakZero {b : ℝ} (h : peakTest b) : b = 0 := by
  obtain ⟨c,d,h⟩ := h
  let f := fun t : ℝ => (1 + (3*b)*t + c*t^2 + d*t^3)^2 - (1+t^2)^3
  have hh : IsLocalMax f 0 := by
    apply IsMaxOn.isLocalMax (s := Set.univ) _ (Filter.univ_mem)
    intro t _
    change f t ≤ f 0
    simp only [f]
    norm_num
    exact h t
  have hi := hasDerivAt_id' (0 : ℝ)
  have h₁ := ((hi.const_mul (3*b)).const_add 1).fun_add ((hi.pow 2).const_mul c)
  have h₂ := h₁.fun_add ((hi.pow 3).const_mul d)
  have h₃ := (h₂.pow 2).fun_sub (((hi.pow 2).const_add 1).pow 3)
  have hw := hh.hasDerivAt_eq_zero h₃
  norm_num at hw
  linarith

end CubicReturn
