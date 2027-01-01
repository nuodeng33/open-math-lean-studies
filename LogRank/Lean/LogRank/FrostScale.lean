module

public import LogRank.MatchScaleSelect

/-! A smaller base for the rank descent. The physical scale and supported width
are unchanged. Only the retention exponent in the budget decreases. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d p t a e r : ℕ}


def Scale (d e t : ℕ) : Prop :=
  ∃ b : ℕ, t = b^(8*d) ∧ Room d (e*(8*d)+2*d*(8*d)) b

structure Budget (r b k q e t P₀ : ℕ) : Prop where
  lo : 2 ≤ b
  valid : Scale q e t
  rank : r^2+r ≤ t^e
  width : cutWidth (r^2+r) q t ≤ b^(2*k+1028)
  power : b^16 = t^q
  log : 1 + (t:ℝ)^(4*q+8) * Real.log ((↑(r^2+r):ℝ)+1) ≤ (P₀:ℝ)^131

theorem raise_base {b E : ℕ} (h : Room d E b) (hbt : b ≤ t) : Room d E t :=
  ⟨h.order, h.base.trans hbt, h.depth.trans hbt⟩

theorem power_ge {b E : ℕ} (h : Room d E b) : b ≤ b^(8*d) :=
  Nat.le_self_pow (by have := h.order; omega) _

theorem Scale.pos (h : Scale d e t) : 0 < t := by
  obtain ⟨b, rfl, hb⟩ := h
  exact hb.pos.trans_le (power_ge hb)

end LogRank.Frost
