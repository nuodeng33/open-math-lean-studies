module

public import LogRank.SwapDualAll

/-! Matrix tests at all sizes are equivalent to one ordered readout, at the same cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] [Fintype X]
  {a : X → I → ℝ} {g : X → J → ℝ} {x : X}

def AllSizes (a : X → I → ℝ) (g : X → J → ℝ) (x : X) (s : ℝ) :=
  ∀ {Z : Type} [Fintype Z] (w : X → Z → ℝ),
    nuclear (gain a x w) ≤ s * nuclear (spendOn a g x w)

theorem AllSizes.bound (he : AllSizes a g x s) : Bound a g x s := by
  intro v
  apply le_trans _ ((nuclear_trace (gain a x v)).trans (he v))
  change (∑ i, v i ⬝ᵥ (a i - a x)) ≤ _
  rw [gain,Matrix.trace_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [dotProduct_comm]
  rfl

theorem all_iff (a : X → I → ℝ) (g : X → J → ℝ) (x : X) (k : ℕ) :
    AllSizes a g x (√k) ↔ Ready a g x k :=
  ⟨fun he => he.bound.ready, fun he _ _ w =>
    ((bound_iff a g x k).mpr he).amplified (Real.sqrt_nonneg _) w⟩

variable [Fintype Y] {f : X → Y → Bool}

def Good (f : X → Y → Bool) (h k q : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (J : Type) (_ : Fintype J)
      (a : X → I → ℝ) (B : Y → I → ℝ) (g : X → J → ℝ),
    Labels f a B h ∧ (∀ i, g i ⬝ᵥ g i = 1) ∧ Fintype.card J ≤ 2^h ∧
      Fintype.card X ≤ 2^q*(univ.filter fun x => AllSizes a g x (√k)).card

omit [Fintype I] [Fintype J] in
theorem good_iff : Good f h k q ↔ Pass f h k q := by
  simp only [Good,Pass,all_iff]

end LogRank.SwapDual
