module

public import LogRank.ScoriaBase

/-! The same physical trajectory has the required free motion and the exact endpoint identity. -/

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

theorem track (hs : Scale h m α c η) (N : ℕ) (u f : Coef Z h)
    (B : Matrix (Key Z h) I ℝ) (κ₀ κ₁ : ℝ) :
    Free (driverMatrix u B) h (radius h α) (bandTime (N+1))
      (labels u B κ₀ κ₁ N) c (signal u B κ₀ κ₁ α N f) :=
  trajectory_free hs.pos (positive₁_pow Z h)
    (Iris.product_law (AxisFlow.axes_left_of (kernel u)) (AxisFlow.axes_left_of B))
    (letters_deep _ _) hs.positive.ne' _ _ (pair₁ f) _

theorem stop (hf : DegreeLE f k) (hk : k+k = h) (hd : 1 ≤ h)
    (N : ℕ) (u : Coef Z h) (B : Matrix (Key Z h) I ℝ) (κ₀ κ₁ α : ℝ) :
    let W := signal u B κ₀ κ₁ α N
    let T := bandTime (N+1)
    W (concat f f) T = W f T * W f T := by
  subst h
  have hu : Q u*(Q u)ᵀ = 1 := AxisFlow.axes_left_of (kernel u)
  have he : weights N (labels u B κ₀ κ₁ N) (bandTime (N+1)) = fun _ => 1 :=
    funext fun _ => W_end _ _
  let r := radius (k+k) α
  let β := labels u B κ₀ κ₁ N
  let T := bandTime (N+1)
  let V := AxisFlow.axes B
  change field (concat f f) r (Q u) V (weights N β T) (tones β T) =
    field f r (Q u) V (weights N β T) (tones β T) *
    field f r (Q u) V (weights N β T) (tones β T)
  change weights N β T = fun _ => 1 at he
  rw [he]
  exact Iris.terminal hf hd hu (AxisFlow.axes_left_of B) r (tones β T)

end LogRank.Scoria
