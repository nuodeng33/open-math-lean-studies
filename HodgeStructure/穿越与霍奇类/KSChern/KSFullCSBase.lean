import KSFullReturned
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

abbrev V := C → ℝ
abbrev End (N : Type*) := Matrix N N ℂ
abbrev Values (N : Type*) := V → End N
abbrev Forms (N : Type*) := V →ₗ[ℝ] Values N

def dd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (u : V) (f : V → W) :=
  fun x => fderiv ℝ f x u

def smooth (A : Forms N) := ∀ u, ContDiff ℝ ∞ (A u)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem ddAdd {f g : V → W} (u : V) (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
    dd u (f+g) = dd u f + dd u g := by
  funext x
  rw [dd,fderiv_add (a.differentiable (by simp) x) (b.differentiable (by simp) x)]
  rfl

theorem ddSub {f g : V → W} (u : V) (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
    dd u (f-g) = dd u f - dd u g := by
  funext x
  rw [dd,fderiv_sub (a.differentiable (by simp) x) (b.differentiable (by simp) x)]
  rfl

theorem ddScale {f : V → W} (u : V) (a : ContDiff ℝ ∞ f) (r : ℝ) :
    dd u (r • f) = r • dd u f := by
  funext x
  rw [dd,fderiv_const_smul (a.differentiable (by simp) x)]
  rfl

theorem ddSmooth {f : V → W} (u : V) (a : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dd u f) :=
  (a.fderiv_right (by simp)).clm_apply contDiff_const

theorem ddCommute {f : V → W} (a : ContDiff ℝ ∞ f) (u v : V) :
    dd u (dd v f) = dd v (dd u f) := by
  funext x
  have m (z : V) (w : V) :
      dd z (dd w f) x = fderiv ℝ (fderiv ℝ f) x z w := by
    unfold dd
    rw [fderiv_clm_apply ((a.fderiv_right (m:=∞) (by simp)).differentiable
      (by simp) x) (differentiableAt_const w)]
    simp
  rw [m,m]
  exact (a.contDiffAt.isSymmSndFDerivAt (by simp)) u v

theorem ddLinear {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (L : W →L[ℝ] W') {f : V → W} (a : ContDiff ℝ ∞ f) (u : V) :
    dd u (fun x => L (f x)) = fun x => L (dd u f x) := by
  funext x
  exact congrArg (fun m : V →L[ℝ] W' => m u)
    (L.hasFDerivAt.comp x (a.differentiable (by simp) x).hasFDerivAt).fderiv

theorem ddMul {f g : Values N} (u : V) (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
    dd u (f*g) = f * dd u g + dd u f * g := by
  funext x
  rw [dd,fderiv_mul' (a.differentiable (by simp) x) (b.differentiable (by simp) x)]
  rfl


end
end KSChern
