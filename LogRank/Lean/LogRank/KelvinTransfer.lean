module

public import LogRank.KelvinDriver
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Free propagation at a fixed amount of heat by an integrating factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

open Set

theorem transfer {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ u ∈ Icc 0 T, ∃ y, HasDerivAt f y u ∧ -a*f u ≤ y)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    f s ≤ exp (a*(t-s)) * f t := by
  let H := fun u => exp (a*(u-s)) * f u
  have hh (u) (hu : u ∈ Icc 0 T) : ∃ y, HasDerivAt H y u ∧ 0 ≤ y := by
    obtain ⟨y,hy,he⟩ := h u hu
    refine ⟨_,((((hasDerivAt_id' u).sub_const s).const_mul a).exp).fun_mul hy,?_⟩
    linarith only [mul_le_mul_of_nonneg_left he (exp_pos (a*(u-s))).le]
  have hm : MonotoneOn H (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro u hu
      obtain ⟨_,hy,_⟩ := hh u hu
      exact hy.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨_,hy,_⟩ := hh u (interior_subset hu)
      exact hy.differentiableAt.differentiableWithinAt
    intro u hu
    obtain ⟨_,hy,hn⟩ := hh u (interior_subset hu)
    rwa [hy.deriv]
  simpa only [H,sub_self,mul_zero,exp_zero,one_mul] using
    hm ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst

structure Budget (M : Matrix I (I × I) ℝ) (d : ℕ) (r T : ℝ) (β : I → ℕ)
    (c ε : ℝ) : Prop where
  degree : 1 ≤ d
  heat_nn : 0 ≤ c
  heat_le : c ≤ 1/4
  small : ε ≤ 1/8
  control : ∀ t ∈ Icc 0 T, Perturb M d r T β c t ε

def second (d : ℕ) (β : I → ℕ) (c : ℝ) (F : ℝ → FieldOf I) (t : ℝ) :=
  sqMean d (warm β c t (F t))

def fourth (d : ℕ) (β : I → ℕ) (c : ℝ) (F : ℝ → FieldOf I) (t : ℝ) :=
  sqMean d (warm β c t (F t) * warm β c t (F t))

def fourthLoad (d : ℕ) (β : I → ℕ) (c : ℝ) (F : ℝ → FieldOf I) (t : ℝ) :=
  load d (fun i => g (β i) t) (warm β c t (F t) * warm β c t (F t))

end LogRank.Kelvin
