module

public import AQuadric.Potential
public import Mathlib.Tactic.NormNum

/-! A-QUADRIC-INFINITY. Parametrize the entire conic at infinity and separate the two nonaxial zeros. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜)

structure General : Prop where
  k : d.κ ≠ 0
  t : d.T ≠ 0
  p : d.p ≠ 0
  q : d.q ≠ 0
  sep : d.p*d.q ≠ 2*d.T
  axis : 3*d.b-d.S 13 ≠ 0
  smooth : d.disc ≠ 0

def boundary (s t : 𝕜) := d.quart (2*s^2) (d.T*t^2) (2*s*t)

theorem factors (s t : 𝕜) :
    d.boundary s t = 8*s^3*t^3*(2*s-d.p*t)*(d.q*s-d.T*t) := by
  unfold boundary quart
  ring

omit [CharZero 𝕜] in
lemma parametrization (s t : 𝕜) :
    2*(2*s^2)*(d.T*t^2) = d.T*(2*s*t)^2 := by ring

theorem on_conic (h : d.General) (u w l : 𝕜) (he : 2*u*w = d.T*l^2)
    (hn : u ≠ 0 ∨ w ≠ 0 ∨ l ≠ 0) :
    (∃! s, ∃ a : 𝕜, a ≠ 0 ∧ u=a*(2*s^2) ∧ w=a*d.T ∧ l=a*(2*s)) ∨
      (u ≠ 0 ∧ w = 0 ∧ l = 0) := by
  by_cases hw : w = 0
  · have hl : l = 0 := by
      rw [hw,mul_zero,eq_comm,mul_eq_zero] at he
      exact eq_zero_of_pow_eq_zero (he.resolve_left h.t)
    exact .inr ⟨by simpa [hw,hl] using hn,hw,hl⟩
  left
  have ht := h.t
  refine ⟨l*d.T/(2*w),⟨w/d.T,div_ne_zero hw ht,?_,by field_simp,by field_simp⟩,?_⟩
  · field_simp
    linear_combination he
  rintro t ⟨a,ha,_,rfl,rfl⟩
  field_simp

theorem distinct_roots (h : d.General) :
    d.p/2 ≠ 0 ∧ d.T/d.q ≠ 0 ∧ d.p/2 ≠ d.T/d.q := by
  have hn : (2:𝕜) ≠ 0 := by norm_num
  refine ⟨div_ne_zero h.p hn,div_ne_zero h.t h.q,?_⟩
  intro he
  exact h.sep ((div_eq_div_iff hn h.q).mp he |>.trans (mul_comm _ _))

end Input

end
end MultiplicationBudget.AQuadric
