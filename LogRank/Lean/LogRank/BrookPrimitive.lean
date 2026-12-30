module

public import LogRank.BrookSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! An antiderivative in the algebraic dual, pinned down at the terminal time. -/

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


open MeasureTheory

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem scalar_pinned (a : ℝ → ℝ) (h : Continuous a) (T : ℝ) :
    ∃ f : ℝ → ℝ, f T = 0 ∧ ∀ s, HasDerivAt f (-a s) s := by
  refine ⟨fun t => ∫ s in t..T, a s,by simp,fun t => ?_⟩
  exact intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem dual_pinned [FiniteDimensional ℝ E] (a : ℝ → E →ₗ[ℝ] ℝ)
    (h : ∀ x, Continuous (fun s => a s x)) (T : ℝ) :
    ∃ f : ℝ → E →ₗ[ℝ] ℝ, f T = 0 ∧ ∀ s, Tangent f (-(a s)) s := by
  let B := Module.finBasis ℝ E
  choose F hF hd using fun i => scalar_pinned _ (h (B i)) T
  refine ⟨fun s => ∑ i, F i s • B.coord i,?_,?_⟩
  · simp only [hF,zero_smul,sum_const_zero]
  intro s
  have he : -a s = ∑ i, (-a s (B i)) • B.coord i := by
    apply LinearMap.ext
    intro x
    have hh := congrArg (a s) (B.sum_repr x)
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    simp only [LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      neg_mul,sum_neg_distrib]
    rw [← hh]
    exact congrArg Neg.neg (sum_congr rfl fun i _ => mul_comm _ _)
  rw [he]
  apply Tangent.sum
  intro i _
  simpa only [smul_zero,add_zero] using (Tangent.const (B.coord i)).smul (hd i s)

theorem pinned_zero {a f : ℝ → E →ₗ[ℝ] ℝ} {T : ℝ}
    (hz : f T = 0) (h : ∀ s, Tangent f (-(a s)) s)
    {x : E} (hx : ∀ s, a s x = 0) (t : ℝ) : f t x = 0 := by
  have hd (s : ℝ) : HasDerivAt (fun s => f s x) 0 s := by
    have hh := h s (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ) x)
    change HasDerivAt (fun s => f s x) (-(a s x)) s at hh
    rwa [hx,neg_zero] at hh
  have he := is_const_of_deriv_eq_zero (f := fun s => f s x)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t T
  simpa only [hz,LinearMap.zero_apply] using he

end LogRank.Square.Fast.Brook
