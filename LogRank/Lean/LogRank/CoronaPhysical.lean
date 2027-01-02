module

public import LogRank.CoronaDrive

/-! Separate the two arms after any chosen time. Only one first-order velocity remains on the late interval. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corona

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t r T : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}
    {w τ v : I → ℝ} {X Y : ℝ → I → R} {L : R →ₗ[ℝ] ℝ}

open Set Iris
variable {Z : Type} [Fintype Z] {f : Coef Z (k+k)}
    {U₀ U₁ : Op Z (k+k)} {D : I → R₁ Z (k+k)} {β : I → ℕ}

def Costs (M : Matrix I (I × I) ℝ) (r T : ℝ) (β : I → ℕ) (D : I → R₁ Z (k+k))
    (f : Coef Z (k+k)) (t a : ℝ) (p : I → ℝ) (c e z b : ℝ) : Prop :=
  let w := dial T β t
  let v := data β t
  let U := atBase M r T β D f t
  let X := coupledInput M D T β
  let Y := coupledVelocity M D T β
  (∀ s ∈ Icc t a, rms (k+k) (hop M (k+k) r w v (U s) (Y s)) ≤ e * race c t s) ∧
  rms (k+k) (hop M (k+k) r w v (U a) (gap p X T a)) ≤ z ∧
  ∀ s ∈ Icc a T,
    rms (k+k) (hop M (k+k) r w v (U s) (Y s-tint p (Y s))) +
      rms (k+k) (twice M (k+k) r w v (U s) (gap p X T s) (Y s)) ≤ b * race c t s

theorem error_bound (hf : DegreeLE f k) (hd : 0 < k+k)
    (hu : U₀*U₀ᵀ = 1) (hv : U₁*U₁ᵀ = 1)
    (hr : r ≠ 0) (β : Axis Z (k+k) → ℕ)
    {e z b c a : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hb : 0 ≤ b)
    (ha : t ≤ a) (hT : a ≤ T)
    (hp : Costs (Iris.product U₀ U₁) r T β (letters U₀ U₁) f t a (trim Z (k+k)) c e z b) :
    let w := dial T β t
    let v := data β t
    let F := field f r U₀ U₁ w v
    let O := field (concat f f) r U₀ U₁ w v
    rms (k+k) (O - F*F) ≤ e/c + z + b/c := by
  let M := Iris.product U₀ U₁
  let D := letters U₀ U₁
  have hD := letters_deep U₀ U₁
  have hm := Iris.product_law hu hv
  have hz := crossing hd (positive₂_pow Z k) hm (coupled_deep hD M T β)
    (coupled_velocity_deep hD M T β) (coupled_velocity hD hd hm T β) hr
    (v := data β t) (fun _ => (V_pos _ _).ne') (dial T β t)
    (trim Z (k+k)) (pair₂ f) hc he hb ha hT hp.1 hp.2.1 hp.2.2
  dsimp only [D,M,dial,data] at hz
  have h₀ := outcome hf hd hu hv r T β t
  dsimp only [dial,data] at h₀
  have h₁ := coupled_square hf hD hd hm r T β t
  dsimp only at h₁
  rw [h₀] at hz
  unfold dial data at hz
  rw [h₁] at hz
  exact hz

end LogRank.Corona
