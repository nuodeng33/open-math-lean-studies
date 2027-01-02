module

public import LogRank.IrisSelection
public import LogRank.IrisDiagonal
public import LogRank.IrisSlots

/-! Pointwise masks, the selected Gram sum, and the unresolved marked output of the physical flow. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d} {g : Coef Z d}
    {α r ε : ℝ}
variable {w v : Axis Z d → ℝ}
variable {c δ ξ a D : ℝ} {T : Type} [Fintype T] {τ : T → ℝ}
    {u : Coef Z d} {P : Op Z d} {N j n : ℕ} {old F : T → Op Z d}
    {z : Fin n → Mica.Ray u N j}

open Mica Real

theorem selected_axes (h : Selected u g P α ε N j ξ D τ old F z a)
    (ho : Fixed old) (i : T) (hD : 0 < D)
    (hf : en (dilate ((d:ℝ)*α) g) ≤ 1)
    (hu : Uᵀ * U = 1) (hu' : U * Uᵀ = 1)
    (hv : Vᵀ * V = 1) (hv' : V * Vᵀ = 1)
    (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1) (hz : ∀ k, 1/2 ≤ v k ∧ v k ≤ 1)
    (ha : 1 ≤ α) (hc : 1 ≤ c)
    (he : 0 ≤ δ) (he' : δ ≤ 1)
    {y₀ y₁ : Coef Z d} (h₀ : old i = axes U y₀) (h₁ : F i = axes V y₁)
    (hh : ∀ k, (w k)^2 ≤ c*Sum.elim y₀ y₁ k + δ/2)
    (x : Coef Z d) (hx : en x ≤ 1) (hfix : Arc.G u N j *ᵥ x = x)
    (hr : r = √(d:ℝ)*α) :
    r^2 * sqMean d (slot g r U V w v (x - F i *ᵥ x)) ≤
      2^(15*d) * (c^d * (4 * budget T d ξ * τ i *
        Mica.score d ξ (physicalPacket r g) (old i + F i) / D) +
        d*δ * (d * (2*c+1)^d * exp (2*(d:ℝ)))) := by
  apply selected_slot h ho i hD hf hu hv hw hz ha hc he he' _ x hx hfix hr
  rw [h₀,h₁,← axes_both]
  exact axisCov_le hu' hv' hh

theorem resolved_axes {x y : Coef Z d} {A : Op Z d} (he : A = axes V y) :
    slot g r U V w v x = slot g r U V w v (x - A *ᵥ x) +
      ∑ i, (y i * (Vᵀ *ᵥ x) i) • site g r U V w v (.inr i) := by
  apply slot_resolve A x (fun i => y i * (Vᵀ *ᵥ x) i)
  rw [he,axes,← mulVec_mulVec,← mulVec_mulVec]
  exact congrArg (V *ᵥ ·) (funext fun i => mulVec_diagonal _ _ i)

end LogRank.Iris
