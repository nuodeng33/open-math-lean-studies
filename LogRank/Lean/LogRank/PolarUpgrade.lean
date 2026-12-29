module

public import LogRank.PolarLead

/-! Three added bits multiply the ratio of the surplus to its complement by at least nine eighths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v s t : ℝ}
  {R : Finset X} {C : Finset Y}

theorem Adaptive.step (h : Adaptive f u c) (hu : 0 < u) (hw : u ≤ 1) :
    Adaptive f (next u) (c+3) := by
  intro R C
  obtain ⟨x,y,hx,hy,hg,H⟩ := h R C
  by_cases hx' : x+y ≤ 1
  · exact lead H h hu hw hx hy hg hx'
  exact (lead H.transpose h.transpose hu hw (by linarith) (by linarith)
    (by linarith) (by linarith)).transpose

theorem inside (hu : 0 < u) (hw : u ≤ 1) :
    0 < next u ∧ next u ≤ 1 := by
  unfold next
  constructor
  · linarith [mul_nonneg hu.le (sub_nonneg.mpr hw)]
  · nlinarith

theorem odds (hw : u ≤ 1) :
    (1-next u)*u*(9/8) ≤ (1-u)*next u := by
  have hn := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hw)
  unfold next
  linarith only [hn]

theorem scale (hu : 0 < u) (hw : u ≤ 1)
    (h : 3*(1-u) ≤ 2*u*((9/8)^(n+1))) :
    3*(1-next u) ≤ 2*next u*((9/8)^n) := by
  by_cases he : u = 1
  · rw [he]
    norm_num [next]
  have hc := (inside hu hw).2
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (lt_of_le_of_ne hw he))
  rw [pow_succ] at h
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hc),
    mul_le_mul_of_nonneg_right (odds hw) (show (0:ℝ) ≤ (9/8)^n by positivity)]

end LogRank.Polar
