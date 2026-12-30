module

public import LogRank.AsymFree
public import LogRank.BlendIteration

/-! Prices for one step of the unrestricted rank bound, with separate tests and dilations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 70000

structure Parameters (k s B : ℕ) : Prop where
  pos : 1 ≤ k
  big : 2^96 ≤ s
  scale : 5000*k ≤ s
  power : B = s^k

def lift (s : ℕ) (z : X → Z → ℝ) : X → Z → ℝ :=
  ((s:ℝ)^132) • (((s:ℝ)^262) • z)

namespace Parameters
variable (h : Parameters k s B)
include h

theorem two : 2 ≤ s := by have := h.pos; have := h.scale;omega

theorem param : s ≤ B := by
  rw [h.power]
  exact Nat.le_self_pow (by have := h.pos;omega) _

theorem small : 32 ≤ B := le_trans (by have := h.scale;have := h.pos;omega) h.param

theorem lo : 2 ≤ B := le_trans h.two h.param

end Parameters

end LogRank.Refine
