module

public import LogRank.SignalOptimum

/-! Strict nonnegativity of relative entropy on the finite simplex,
including zero coordinates of the alternative law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset

variable {X : Type} [Fintype X] {p u : X → ℝ}

def avg (w : X → ℝ) := (∑ x, w x)/(Fintype.card X:ℝ)

def relative (u p : X → ℝ) := div u - avg (fun x => u x*Real.log (p x))

theorem strict_point {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    x-y < x*Real.log x - x*Real.log y := by
  rcases hx.eq_or_lt with he|he
  · rw [← he]
    linarith only [hy]
  have ht := Real.log_lt_sub_one_of_pos (div_pos hy he)
    (show y/x ≠ 1 from fun h => hne ((div_eq_one_iff_eq he.ne').mp h).symm)
  have hh := mul_lt_mul_of_pos_left ht he
  rw [Real.log_div hy.ne' he.ne',mul_sub x (y/x),mul_div_cancel₀ _ he.ne'] at hh
  linarith only [hh]

theorem relative_self (p : X → ℝ) : relative p p = 0 := sub_self _

theorem Law.relative_pos [Nonempty X] (hu : Law u) (hp : Law p) (h : ∀ x, 0 < p x)
    (hne : u ≠ p) : 0 < relative u p := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ p i := by
    by_contra! ht
    exact hne (funext ht)
  have hs := sum_lt_sum (s := univ) (f := fun x => u x-p x)
    (g := fun x => u x*Real.log (u x)-u x*Real.log (p x))
    (fun x _ => by
      by_cases hx : u x = p x
      · simp only [hx,sub_self,le_refl]
      exact (strict_point (hu.pos _) (h _) hx).le)
    ⟨i,mem_univ _,strict_point (hu.pos _) (h _) hi⟩
  rw [sum_sub_distrib,hu.total,hp.total,sub_self,sum_sub_distrib] at hs
  unfold relative div avg
  rw [← sub_div]
  exact div_pos hs (by positivity)

theorem Law.relative_nonneg [Nonempty X] (hu : Law u) (hp : Law p) (h : ∀ x, 0 < p x) :
    0 ≤ relative u p := by
  by_cases he : u = p
  · rw [he,relative_self]
  exact (hu.relative_pos hp h he).le

end LogRank.Signal
