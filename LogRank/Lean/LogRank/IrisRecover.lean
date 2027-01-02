module

public import LogRank.IrisReturn

/-! Critical squared growth throughout the primary bands is enough to recover the pairing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d} {g : Coef Z d}
    {α r ε : ℝ}
variable {u : Coef Z d} {N : ℕ} {X : ℝ}

theorem recover (hd : 1 ≤ d) (hg : en g ≤ 1) (hu : en u ≤ 1)
    (hc : central u) (hz : g (Jet.empty Z d) = 0)
    (hV : Vᵀ * V = 1) (hr : r^2 = d*α^2) (ha : 1 ≤ α)
    (w v : ℕ → Axis Z d → ℝ)
    (hw : ∀ j ≤ N, ∀ i, 0 ≤ w j i ∧ w j i ≤ 1)
    (hv : ∀ j ≤ N, ∀ i, 1/2 ≤ v j i ∧ v j i ≤ 1)
    (he : ∀ j ≤ N, ∀ i, w j (Sum.inl i) =
      W (bandTime (N+1)) (band u N i) (bandTime j))
    (hX : 0 ≤ X) (hf : ∀ j ≤ N, sqMean d (field g r (Q u) V (w j) (v j)) ≤
      ((16:ℝ)^j * X)^2) :
    |g ⬝ᵥ u| ≤ (16^N:ℝ)⁻¹ + (16*N + 4^d) * 2^(6*d+1) * X := by
  let Y : ℝ := 2^(6*d+1)*X
  have h m (hm : m ≤ N) :
      en ((Arc.stem Z d * Arc.G u N m)ᵀ *ᵥ g) ≤ ((16:ℝ)^m * Y)^2 := by
    apply (prefix_field hd hc hm rfl hV (hw m hm) (hv m hm) hr ha (he m hm) g).trans
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf m hm)
      (by positivity)) (by positivity)).trans_eq ?_
    rw [show 12*d = 6*d*2 by omega,pow_mul]
    unfold Y
    rw [pow_succ (2:ℝ) (6*d)]
    ring
  apply (unwind h hg hu hz (by unfold Y; positivity)).trans_eq
  unfold Y
  ring

end LogRank.Iris
