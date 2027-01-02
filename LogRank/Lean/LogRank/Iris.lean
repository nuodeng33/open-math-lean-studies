module

public import LogRank.IrisExpose
public import LogRank.IrisSnapshot
public import LogRank.IrisVelocity
public import LogRank.IrisScaled
public import LogRank.IrisRecover

/-! The scaled two-clock field recovers the genuine physical coefficient pairing at the critical price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
open Real
variable {Z L H : Type} [Fintype Z] [Fintype L] [Fintype H]
    {d N j : ℕ} {u g : Coef Z d}
    {A : Matrix (Key Z d) L ℝ} {B : Matrix (Key Z d) H ℝ}
    {P Q₀ : Op Z d} {α r κ₀ κ₁ ε δ s : ℝ}

open Sobolev
variable {m n : ℕ} {X : ℝ}

theorem recovery (hg : en g ≤ 1) (hu : en u ≤ 1) (hc : central u)
    (hd : 1 ≤ d) (hz : g (Jet.empty Z d) = 0)
    (hb : 1 ≤ (16:ℝ)^m * κ₀) (hk : 0 < κ₀) (hm : N+m ≤ n)
    (hr : r^2 = d*α^2) (ha : 1 ≤ α) (hX : 0 ≤ X)
    (hf : ∀ j ≤ N,
      let l := schedule (kernel u) B κ₀ κ₁ n
      let t := bandTime (j+m)
      sqMean d (field g r (Q u) (AxisFlow.axes B) (weights n l t) (tones l t)) ≤
        ((16:ℝ)^(j+m) * X)^2) :
    |g ⬝ᵥ u| ≤ (16^N:ℝ)⁻¹ + (16*N + 4^d) * 2^(6*d+1) * (16^m * X) := by
  let Y : ℝ := 2^(6*d+1)*(16^m * X)
  have h j (hj : j ≤ N) :
      en ((Arc.stem Z d * Arc.G u N j)ᵀ *ᵥ g) ≤ ((16:ℝ)^j * Y)^2 := by
    apply (clock_prefix hc hd hb hk hj hm hr ha B κ₁ g).trans
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf j hj)
      (by positivity)) (by positivity)).trans_eq ?_
    rw [show 12*d = 6*d*2 by omega,pow_mul]
    unfold Y
    rw [pow_succ (2:ℝ) (6*d),pow_add (16:ℝ)]
    ring
  apply (unwind h hg hu hz (by unfold Y; positivity)).trans_eq
  unfold Y
  ring

end LogRank.Iris
