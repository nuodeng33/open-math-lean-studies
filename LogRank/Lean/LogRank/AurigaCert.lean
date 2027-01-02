module

public import LogRank.AurigaInverse
public import LogRank.AurigaScale
public import LogRank.ThermoCert

/-! Uniform direct and rotated inverse prices with separate speeds, times and spectral scales. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

variable {p ρ k : I → ℝ} {q τ' k' : J → ℝ}
    {M : Matrix I (I × I) ℝ} {R : Matrix J (J × J) ℝ}

theorem block_cert [DecidableEq I] [DecidableEq J]
    (h₀ : ChainBound (diagonal p) M 4) (h₁ : ChainBound (diagonal q) R 4)
    (hx : Control (fun _ => True) p ρ k) (hy : Control (fun _ => True) q τ' k')
    {w : I ⊕ J → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    Thermo.Cert (Iris.block M R) w (Sum.elim ρ τ') (Sum.elim k k') := by
  intro h _ u v z U V W _ _ _ hu hv hz
  obtain ⟨hc,ht⟩ := inv_pair h₀ h₁ hx hy hw h
  exact ⟨scaled_cost hc hu hv hz,scaled_turns ht hu hv hz⟩

variable {X : Matrix (Key Z d) J ℝ} {Y : Matrix (Key Z d) L ℝ}
    {a₀ a₁ N₀ N₁ : ℕ} {t₀ t₁ κ₀ κ₁ : ℝ}

theorem cert (hx : Helio.Rotation X (product Z d)) (hy : Helio.Rotation Y (product Z d))
    (h₀ : a₀ = 1 ∨ a₀ = 2) (h₁ : a₁ = 1 ∨ a₁ = 2)
    (hk₀ : 0 < κ₀) (hk₁ : 0 < κ₁)
    (hm₀ : κ₀^2 * Angle.mass X ≤ 1) (hm₁ : κ₁^2 * Angle.mass Y ≤ 1)
    (ht₀ : t₀ ≤ bandTime (N₀+1)) (ht₁ : t₁ ≤ bandTime (N₁+1))
    {w : Key Z d ⊕ Key Z d → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    let p₀ := AxisFlow.clock X a₀ κ₀ N₀
    let p₁ := AxisFlow.clock Y a₁ κ₁ N₁
    Thermo.Cert (Iris.block (changeProduct (AxisFlow.axes X)) (changeProduct (AxisFlow.axes Y)))
      w (Sum.elim (rate t₀ ∘ p₀) (rate t₁ ∘ p₁))
        (Sum.elim (weight t₀ ∘ p₀) (weight t₁ ∘ p₁)) :=
  block_cert (change_chain hx) (change_chain hy) (controls h₀ hk₀ hm₀ ht₀)
    (controls h₁ hk₁ hm₁ ht₁) hw

end LogRank.Auriga
