module

public import LogRank.BrookEmitWeighted

/-! Creation estimates at absolute scale, including arbitrary output restrictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

variable {h : ℕ} {s : Finset I} {C : ℝ} {Tₕ : Matrix I (V × Tape I h) ℝ}
    {q : FieldOf I}

/-- Full creation estimate with an output support and arbitrary nonnegative rotation
bound. The rotation pays for the gradient on the support only. -/
theorem emitWord_support_le (hc : 0 < C) (ht : Cost Tₕ C)
    (hr : Cost (Exchange.turn Tₕ) (C*δ^2)) (hδ : 0 ≤ δ) (hs : RowSupport Tₕ s)
    (hh : 1 ≤ h) (hh' : h ≤ d) (hq : Within d q) :
    (∑ v, sqMean (d+h) (emitWord Tₕ q v)) ≤
      C * ((d:ℝ)^h * (8^h*sqMean d q + δ * ∑ i ∈ s, sqMean d (part i q))) := by
  cases h with
  | zero => omega
  | succ h =>
    obtain ⟨ha,hb⟩ := normalize_tensor hc ht hr
    apply remove_scaling hc
    have hw := emitWord_weighted ha hb hδ (hs.scale _) hq
      (show d-1+(h+1) ≤ d+(h+1) by omega)
    have he (i : I) := sqMean_shift (hq.part i)
      (show d-1 ≤ d+(h+1) by omega) (Nat.sub_le _ _)
    have hf := sqMean_shift hq (show d ≤ d+(h+1) by omega) le_rfl
    simp only [emitWord_scale,hf,he] at hw
    exact hw.trans (weighted_factor h hh' (sqMean_nn _))

end LogRank.Square.Fast.Brook
