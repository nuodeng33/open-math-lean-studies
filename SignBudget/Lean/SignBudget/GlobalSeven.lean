module

public import SignBudget.ChartSeven
public import SignBudget.Controls.Row1
public import SignBudget.Controls.Row2
public import SignBudget.Controls.Row3
public import SignBudget.Controls.Row4
public import SignBudget.Controls.Row5
public import SignBudget.Controls.Row6
public import SignBudget.Controls.Row7
public import SignBudget.Controls.Row8

@[expose] public section

/-!
# Global optimality on the real obstruction surface

Write d=1-b and set y=a/d, u=5(β-b)/(3d), l=c/(β-b) and t=1/(1-β).
Strict improvement over the corner β would force 0<u<1 and -1<l<1.
After division by d^9 the obstruction has degree at most four in u.
Its degree-eight Bernstein expansion has eight strictly positive rows
and one nonnegative row. This eliminates all possible improvements.
-/

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
open Set Polynomial
open scoped Polynomial
noncomputable section
namespace SignBudget.Four

namespace Controls

theorem blossom (y u l t : ℝ) :
    radial y (3/5*u*l) (t*(1-3/5*u)) =
    (1-u)^8 * radial y 0 t +
    8*u*(1-u)^7 * row1 y l t +
    28*u^2*(1-u)^6 * row2 y l t +
    56*u^3*(1-u)^5 * row3 y l t +
    70*u^4*(1-u)^4 * row4 y l t +
    56*u^5*(1-u)^3 * row5 y l t +
    28*u^6*(1-u)^2 * row6 y l t +
    8*u^7*(1-u) * row7 y l t +
    u^8 * row8 y l t := by
  unfold radial row1 row2 row3 row4 row5 row6 row7 row8
  ring

theorem interior (y u l t : ℝ) (hu : 0 < u) (hu' : u < 1)
    (hl : -1 < l) (hl' : l < 1) (ht : 1.690 < t) (ht' : t < 1.691)
    (h0 : 0 ≤ radial y 0 t) : 0 < radial y (3/5*u*l) (t*(1-3/5*u)) := by
  have h₁ := positive1 y l t ht ht' hl hl'
  have h₂ := positive2 y l t ht ht' hl hl'
  have h₃ := positive3 y l t ht ht' hl hl'
  have h₄ := positive4 y l t ht ht' hl hl'
  have h₅ := positive5 y l t ht ht' hl hl'
  have h₆ := positive6 y l t ht ht' hl hl'
  have h₇ := positive7 y l t ht ht' hl hl'
  have h₈ := positive8 y l t ht ht' hl hl'
  have hv := sub_pos.mpr hu'
  rw [blossom]
  positivity

end Controls

open Controls

theorem global_seven {β : ℝ} (hβ : β ∈ Icc 0.408400060469 0.408400060470)
    (hbase : ∀ y : ℝ, 0 ≤ -obstructionAt (C y * Z + remainder7 β 0))
    (a b c : ℝ) (he : obstructionAt (C a * Z + remainder7 b c) = 0) :
    β ≤ |b| + |c| := by
  by_contra! h
  have hb : b < β := by linarith [abs_nonneg c,le_abs_self b]
  obtain ⟨hbl,hbu⟩ := hβ
  have hp : 0 < 1-β := by linarith
  have hd : 0 < 1-b := by linarith
  have he' := sub_pos.mpr hb
  let y := a/(1-b)
  let t := (1-β)⁻¹
  let u := 5*(β-b)/(3*(1-b))
  let l := c/(β-b)
  have ht : 1.690 < t := by
    rw [show t = 1/(1-β) by rw [one_div],lt_div_iff₀ hp]
    linarith
  have ht' : t < 1.691 := by
    rw [show t = 1/(1-β) by rw [one_div],div_lt_iff₀ hp]
    linarith
  have hu : 0 < u := by unfold u; positivity
  have hu' : u < 1 := by
    unfold u
    rw [div_lt_one (by positivity : 0 < 3*(1-b))]
    linarith [neg_le_abs b, abs_nonneg c]
  have hl : -1 < l := by
    rw [show l = c/(β-b) from rfl, lt_div_iff₀ he']
    linarith [le_abs_self b, neg_le_abs c]
  have hl' : l < 1 := by
    rw [show l = c/(β-b) from rfl, div_lt_one he']
    linarith [le_abs_self b, le_abs_self c]
  have h₀ : 0 ≤ radial y 0 t := by
    have hg := hbase (y*(1-β))
    rw [rescale _ _ _ (by linarith),mul_div_cancel_right₀ _ hp.ne',zero_div] at hg
    exact nonneg_of_mul_nonneg_right hg (pow_pos hp 9)
  have hpos := interior y u l t hu hu' hl hl' ht ht' h₀
  have h₁ : 3/5*u*l = c/(1-b) := by
    unfold l u
    field_simp
  have h₂ : t*(1-3/5*u) = (1-b)⁻¹ := by
    unfold t u
    field_simp
    ring
  rw [h₁,h₂] at hpos
  have hp' : 0 < -obstructionAt (C a * Z + remainder7 b c) := by
    rw [rescale _ _ _ (by linarith)]
    exact mul_pos (pow_pos hd _) hpos
  rw [he,neg_zero] at hp'
  exact lt_irrefl _ hp'

end SignBudget.Four
