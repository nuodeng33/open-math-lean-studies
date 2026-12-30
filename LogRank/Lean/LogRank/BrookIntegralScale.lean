module

public import LogRank.BrookIntegral
public import LogRank.BrookTravel

/-! Normalize a primitive by the logarithmic speed of its own band. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


variable {X Y : ℝ → I → R} {L : R →ₗ[ℝ] ℝ} {T : ℝ}
    {A : ℝ → I → streamRing X →ₗ[ℝ] ℝ}

def weightMark (r T : ℝ) (i : ℕ) (s : ℝ) := r * W T i s / √(b i s)

theorem weightMark_sqrt (r T : ℝ) (i : ℕ) (s : ℝ) :
    √(b i s) * weightMark r T i s = r * W T i s := by
  rw [weightMark,mul_div_cancel₀ _ (Real.sqrt_pos.mpr (b_pos i s)).ne']

theorem weightMark_deriv (r T : ℝ) (i : ℕ) (s : ℝ) :
    HasDerivAt (weightMark r T i) ((1 + b i s / 2)*weightMark r T i s) s := by
  unfold weightMark
  simp only [mul_div_assoc]
  apply ((hasDerivAt_W_div_sqrt_b T i s).const_mul r).congr_deriv
  ring

omit [Fintype I] in
theorem IntegralData.scale_rate (h : IntegralData X Y L T A)
    (β : I → ℕ) (r t : ℝ) (i : I) :
    Tangent (fun s => weightMark r T (β i) s • A s i)
      ((1 + b (β i) t / 2) • (weightMark r T (β i) t • A t i) -
        weightMark r T (β i) t • streamMark X L t (Y t i)) t := by
  simpa only [smul_smul,smul_neg,sub_eq_add_neg] using
    (h.rate t i).smul (weightMark_deriv r T (β i) t)

def integralField (M : Matrix I (I × I) ℝ) (d : ℕ) (r T : ℝ) (β : I → ℕ)
    (X : ℝ → I → R) (A : ℝ → I → streamRing X →ₗ[ℝ] ℝ) (t : ℝ) (i : I) : FieldOf I :=
  picture M d r (fun j => W T (β j) t) (fun j => V (β j) t) (streamArg X)
    (weightMark r T (β i) t • A t i)

theorem IntegralData.stop_field (h : IntegralData X Y L T A) (M : Matrix I (I × I) ℝ)
    (d : ℕ) (r : ℝ) (β : I → ℕ) : integralField M d r T β X A T = 0 := by
  funext i
  rw [integralField,h.stop,smul_zero,picture,showAt_zero_test]
  rfl

theorem integralField_sqrt (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (β : I → ℕ)
    (X : ℝ → I → R) (A : ℝ → I → streamRing X →ₗ[ℝ] ℝ) (T t : ℝ) (i : I) :
    (↑√(b (β i) t):ℂ) • integralField M d r T β X A t i =
      picture M d r (fun j => W T (β j) t) (fun j => V (β j) t) (streamArg X)
        ((r * W T (β i) t) • A t i) := by
  rw [integralField,picture,picture,← showAt_scale_test,smul_smul,weightMark_sqrt]

end LogRank.Square.Fast.Brook
