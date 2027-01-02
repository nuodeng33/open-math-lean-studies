module

public import LogRank.ScoriaHeight

/-! A large coefficient pairing forces a large real peak on the selected spectrum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Scoria

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica Set Kelvin
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u f : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ X c e : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j} {φ : ℝ → ℝ}

def value (u : Coef Z h) (B : Matrix (Key Z h) I ℝ) (κ₀ κ₁ α : ℝ)
    (N : ℕ) (f : Coef Z h) (φ : ℝ → ℝ) (c t : ℝ) :=
  rated h (labels u B κ₀ κ₁ N) c (signal u B κ₀ κ₁ α N f) φ t

def charge (h l j : ℕ) (X : ℝ) :=
  (16^j:ℝ)⁻¹ + (16*j + 4^h) * 2^(6*h+1) * (16^l * X)

set_option maxHeartbeats 800000 in
theorem real_peak
    (hr : Virga.Run K d ρ ε δ α f u P N₀ j e b κ₀ κ₁ times old F z a)
    (hs : Scale h m α c η)
    (hφ : UpperSlope (bandTime (N+1)) φ) (hp : φ 0 ≤ 0)
    (hmax : ∀ x ∈ Icc 0 (bandTime (N+1)),
      value u (slab atom z a) κ₀ κ₁ α N f φ c x ≤
        value u (slab atom z a) κ₀ κ₁ α N f φ c t)
    {J : ℕ} (hu : 1 ≤ (16:ℝ)^l * κ₀) (hn : J+l ≤ N)
    (hX : 0 ≤ X) (hv : charge h l J X < |f ⬝ᵥ u|) :
    X^4 < value u (slab atom z a) κ₀ κ₁ α N f φ c t := by
  by_contra! he
  refine hv.not_ge (hr.recover N l J hs.pos hu hn X hX ?_)
  intro i hi
  have h₀ := bandTime_nonneg (i+l)
  have h₁ : bandTime (i+l) ≤ bandTime (N+1) := bandTime_mono (by omega)
  have h₂ := hφ 0 _ le_rfl h₀ h₁
  have h₃ : φ (bandTime (i+l)) ≤ 2*bandTime (i+l) := by linarith only [hp,h₂]
  have hh : Within h (signal u (slab atom z a) κ₀ κ₁ α N f (bandTime (i+l))) :=
    showAt_within ..
  exact critical (β := labels u (slab atom z a) κ₀ κ₁ N) (φ := φ)
    (q := signal u (slab atom z a) κ₀ κ₁ α N f) (X := X) hs.heat hh h₃
      ((hmax _ ⟨h₀,h₁⟩).trans he)

end LogRank.Scoria
