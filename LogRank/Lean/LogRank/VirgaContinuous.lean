module

public import LogRank.VirgaObserve

/-! The second clock runs at double speed on every real observation time, without a discretization charge. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Virga

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u g : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j}

def amp (a : ℕ) (κ t : ℝ) := κ * exp ((a:ℝ)*t)

theorem amp_pos (p : ℕ) (hk : 0 < κ₀) (t : ℝ) : 0 < amp p κ₀ t := by
  unfold amp
  positivity

def board (K d h j : ℕ) (ρ ε δ b R S : ℝ) :=
  ∑ i ∈ range (h+1), |AdjoinPlus.price K d h i ρ ε δ R S (b^2*8) (remainder h j ε b)|

def observer (K d h j N : ℕ) (ρ ε δ b κ₀ κ₁ t : ℝ) :=
  paid h N t (board K d h j ρ ε δ b (amp 1 κ₀ t) (amp 2 κ₁ t))

def path (A : Matrix (Key Z h) I ℝ) (κ₀ κ₁ : ℝ) (N : ℕ) (u : Coef Z h) (t : ℝ)
    (α : ℝ) (f : Coef Z h) :=
  let l := schedule (kernel u) A κ₀ κ₁ N
  field f (√(h:ℝ)*α) (Q u) (AxisFlow.axes A) (weights N l t) (tones l t)

theorem continuous_square (hu : Jade.Target P ε u) (hj : j ≤ N₀)
    (hw : ∀ s, 1 ≤ s → s ≤ h → Fold.Screen K d s ρ ε δ α g u P)
    {τ : T → ℝ} {e : ℝ} (hz : Selected u g P α ε N₀ j e (b^2) τ old F z a)
    (hg : g (Jet.empty Z h) = 0) (hcap : en (dilate ((h:ℝ)*α) g) ≤ 1) (hl : 1 ≤ α)
    (h₀ : 0 < κ₀) (h₁ : 0 < κ₁) (ht : t ≤ bandTime (N+1)) (he : Iris.tail N t ≤ 1) :
    sqMean h (path (slab atom z a) κ₀ κ₁ N u t α (concat g g)) ≤
      observer K d h j N ρ ε δ b κ₀ κ₁ t := by
  obtain ⟨U,hr⟩ := shrink_exists (kernel u) (AxisFlow.ridge_pos 1 h₀ t)
  obtain ⟨V,hs⟩ := shrink_exists (slab atom z a) (AxisFlow.ridge_pos 2 h₁ t)
  apply observable hg hcap hl hr hs h₀ h₁ ht he
  apply joint_price (R := amp 1 κ₀ t) (S := amp 2 κ₁ t) hu hj hw hz hr hs
  · unfold board
    positivity
  intro i _ hi
  apply le_trans (le_abs_self _)
  exact single_le_sum (f := fun s =>
    |AdjoinPlus.price K d h s ρ ε δ (amp 1 κ₀ t) (amp 2 κ₁ t)
      (b^2*8) (remainder h j ε b)|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))

end LogRank.Virga
