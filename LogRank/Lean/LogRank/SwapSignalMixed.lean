module

public import LogRank.SwapSignalTrace

/-! One positive certificate excludes all cheap syntheses from actual columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapSignal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm BlockMoment SwapBasis SwapDual
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] [Fintype X]
  {a : X → I → ℝ} {g : X → J → ℝ} {x : X}
variable {w : X → I → ℝ}
variable {f : X → Y → Bool} {q₀ : I → ℝ} {z : J → ℝ}

variable [Fintype Z] {L : Z → Y} {b u : Z → I → ℝ} {d : Z → J → ℝ}

def series (f : X → Y → Bool) (x : X) (L : Z → Y)
    (b u : Z → I → ℝ) (d : Z → J → ℝ) :=
  ∑ z, (-Paths.signed f x (L z)) • vecMulVec (b z) (tensor (u z) (d z))

theorem series_pair (w : X → I → ℝ) (x : X) (u : Z → I → ℝ)
    (ha : ∀ z i, b z ⬝ᵥ a i = Paths.signed f i (L z))
    (hg : ∀ z i, d z ⬝ᵥ g i = Paths.signed f i (L z)) :
    (series f x L b u d * (SwapDual.test a g x w)ᵀ).trace =
      ((∑ z, vecMulVec (b z) (u z)) * (gain a x w)ᵀ).trace := by
  rw [series,Matrix.sum_mul,Matrix.sum_mul,trace_sum,trace_sum]
  apply sum_congr rfl
  intro z _
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,outer_pair,outer_pair,
    mulVec_transpose,mulVec_transpose,← dotProduct_mulVec,← dotProduct_mulVec,
    column w x _ (ha z) (hg z),← mul_assoc,neg_mul_neg,← sq,
    _root_.LogRank.Angle.sign_square,one_mul]

theorem Certificate.excludes (hw : Certificate a g x k w)
    (ha : ∀ z i, b z ⬝ᵥ a i = Paths.signed f i (L z))
    (hg : ∀ z i, d z ⬝ᵥ g i = Paths.signed f i (L z))
    (hp : ((∑ z, vecMulVec (b z) (u z)) - 1).PosSemidef) :
    ¬ SmallMap (series f x L b u d) k := by
  intro hh
  have hm := hh.bound (SwapDual.test a g x w)
  rw [series_pair w x u ha hg] at hm
  exact hw.gap.not_ge ((positive_trace hw.positive hp).trans hm)

/-- The same weights defeat every list, including repeated or omitted columns,
independently chosen readouts and arbitrary real synthesis vectors. -/
theorem Certificate.large (hw : Certificate a g x k w)
    (ha : ∀ z i, b z ⬝ᵥ a i = Paths.signed f i (L z))
    (hg : ∀ z i, d z ⬝ᵥ g i = Paths.signed f i (L z))
    (hp : ((∑ z, vecMulVec (b z) (u z)) - 1).PosSemidef) :
    ∃ v, (k:ℝ) * (v ⬝ᵥ v) < ((series f x L b u d)ᵀ *ᵥ v) ⬝ᵥ
      ((series f x L b u d)ᵀ *ᵥ v) := by
  by_contra! hn
  exact hw.excludes ha hg hp hn

end LogRank.SwapSignal
