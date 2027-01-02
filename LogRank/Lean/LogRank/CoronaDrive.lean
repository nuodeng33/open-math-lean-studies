module

public import LogRank.CoronaCross
public import LogRank.BrookFluxPair
public import LogRank.VirgaRank

/-! The discrepancy between the observed square and the ordinary square on the doubled trajectory. -/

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

def dial (T : ℝ) (β : I → ℕ) (t : ℝ) (i : I) := W T (β i) t

def data (β : I → ℕ) (t : ℝ) (i : I) := V (β i) t

def walk (M : Matrix I (I × I) ℝ) (r T : ℝ) (β : I → ℕ)
    (D : I → R₁ Z (k+k)) (f : Coef Z (k+k)) (t : ℝ) :=
  picture M (k+k) r (dial T β t) (data β t) D (pair₁ f)

theorem outcome (hf : DegreeLE f k) (hd : 0 < k+k)
    (hu : U₀*U₀ᵀ = 1) (hv : U₁*U₁ᵀ = 1)
    (r T : ℝ) (β : Axis Z (k+k) → ℕ) (t : ℝ) :
    let M := Iris.product U₀ U₁
    let D := letters U₀ U₁
    let X := coupledInput M D T β
    picture M (k+k) r (dial T β t) (data β t) (X T) (pair₂ f) =
      walk M r T β D (concat f f) t := by
  intro M D X
  have hh := letters_deep U₀ U₁
  have he : X T = split Z k ∘ D := by
    unfold X coupledInput
    simp only [W_end]
    exact (path_terminal hh.word_left hh.word_right hd (positive₂_pow Z k) M).trans
      (letters_split hu hv).symm
  rw [he]
  exact showAt_path_output hf M _ _ _ _

def trim (Z : Type) (d : ℕ) : Axis Z d → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

def atBase (M : Matrix I (I × I) ℝ) (r T : ℝ) (β : I → ℕ)
    (D : I → R₁ Z (k+k)) (f : Coef Z (k+k)) (t s : ℝ) :=
  view M (k+k) r (dial T β t) (data β t) (pair₂ f) (coupledInput M D T β s)

end LogRank.Corona
