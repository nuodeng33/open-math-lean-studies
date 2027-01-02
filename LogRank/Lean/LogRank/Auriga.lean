module

public import LogRank.AurigaRun

/-! Two spectral clocks with either independent terminal times or one common physical time. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

variable {X : Matrix (Key Z d) J ℝ} {Y : Matrix (Key Z d) L ℝ}
    {a₀ a₁ N₀ N₁ : ℕ} {t₀ t₁ κ₀ κ₁ : ℝ} {m D₀ : ℕ} {r ε : ℝ}

theorem joined_run (hx : Helio.Rotation X (product Z d)) (hy : Helio.Rotation Y (product Z d))
    (h₀ : a₀ = 1 ∨ a₀ = 2) (h₁ : a₁ = 1 ∨ a₁ = 2)
    (hk₀ : 0 < κ₀) (hk₁ : 0 < κ₁)
    (hm₀ : κ₀^2 * Angle.mass X ≤ 1) (hm₁ : κ₁^2 * Angle.mass Y ≤ 1)
    (ht₀ : t₀ ≤ bandTime (N₀+1)) (ht₁ : t₁ ≤ bandTime (N₁+1))
    {w : Key Z d ⊕ Key Z d → ℝ} (hw : ∀ i, |w i| ≤ 1)
    (hd : 1 ≤ D₀) (hm : D₀ ≤ 2^m) (hr : 0 < r) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 2^40 * ((m:ℝ)+2) * √(D₀:ℝ) ≤ ε * r) :
    let p₀ := AxisFlow.clock X a₀ κ₀ N₀
    let p₁ := AxisFlow.clock Y a₁ κ₁ N₁
    Thermo.Run (Iris.block (changeProduct (AxisFlow.axes X)) (changeProduct (AxisFlow.axes Y)))
      w (Sum.elim (rate t₀ ∘ p₀) (rate t₁ ∘ p₁))
        (Sum.elim (weight t₀ ∘ p₀) (weight t₁ ∘ p₁))
        (Sum.elim (fun i => g (p₀ i) t₀) (fun i => g (p₁ i) t₁)) D₀ m r ε := by
  intro p₀ p₁
  refine ⟨cert hx hy h₀ h₁ hk₀ hk₁ hm₀ hm₁ ht₀ ht₁ hw,
    ?_,?_,?_,?_,hd,hm,hr,he,he',hs⟩
  · rintro (i|i) <;> exact weight_pos _ _
  · rintro (i|i) <;> exact weight_le_one _ _
  · rintro (i|i) <;> exact split _ _
  rintro (i|i) <;> exact Thermo.rate_le _ _

omit [Fintype I] [Fintype J] in
theorem comp_elim (f : ℕ → ℝ) (p : I → ℕ) (q : J → ℕ) :
    f ∘ Sum.elim p q = Sum.elim (f ∘ p) (f ∘ q) := by
  ext (i|i) <;> rfl

theorem common_cert (hx : Helio.Rotation X (product Z d)) (hy : Helio.Rotation Y (product Z d))
    (hk₀ : 0 < κ₀) (hk₁ : 0 < κ₁)
    (hm₀ : κ₀^2 * Angle.mass X ≤ 1) (hm₁ : κ₁^2 * Angle.mass Y ≤ 1)
    (ht : t ≤ bandTime (N+1)) :
    let p := Sum.elim (AxisFlow.clock X 1 κ₀ N) (AxisFlow.clock Y 2 κ₁ N)
    Thermo.Cert (Iris.block (changeProduct (AxisFlow.axes X)) (changeProduct (AxisFlow.axes Y)))
      (fun i => Brook.W (bandTime (N+1)) (p i) t) (rate t ∘ p) (weight t ∘ p) := by
  dsimp only
  rw [comp_elim,comp_elim]
  apply cert hx hy (Or.inl rfl) (Or.inr rfl) hk₀ hk₁ hm₀ hm₁ ht ht
  intro i
  rw [abs_of_pos (W_pos _ _ _)]
  exact W_le_one _ ht

theorem common_run (hx : Helio.Rotation X (product Z d)) (hy : Helio.Rotation Y (product Z d))
    (hk₀ : 0 < κ₀) (hk₁ : 0 < κ₁)
    (hm₀ : κ₀^2 * Angle.mass X ≤ 1) (hm₁ : κ₁^2 * Angle.mass Y ≤ 1)
    (ht : t ≤ bandTime (N+1)) (hd : 1 ≤ D₀) (hm : D₀ ≤ 2^m)
    (hr : 0 < r) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 2^40 * ((m:ℝ)+2) * √(D₀:ℝ) ≤ ε * r) :
    let p := Sum.elim (AxisFlow.clock X 1 κ₀ N) (AxisFlow.clock Y 2 κ₁ N)
    Thermo.Run (Iris.block (changeProduct (AxisFlow.axes X)) (changeProduct (AxisFlow.axes Y)))
      (fun i => Brook.W (bandTime (N+1)) (p i) t) (rate t ∘ p) (weight t ∘ p)
      (fun i => g (p i) t) D₀ m r ε := by
  intro p
  exact run p (fun _ => t) (common_cert hx hy hk₀ hk₁ hm₀ hm₁ ht)
    hd hm hr he he' hs

end LogRank.Auriga
