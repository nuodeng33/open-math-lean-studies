module

public import LogRank.SkylarkSpan

/-! The smaller prefix pays also for all the columns it can see in a larger one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


open Jade (Input Target Active form)

theorem conjugate (H : Op Z d) (f : Coef Z d) (L : ℝ) :
    Hᵀ * form L (down Z d) f * H = form L (down Z d * H) f := by
  simp only [form,transpose_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

theorem one_side (hf : Input m k L η ξ f P) {ε : ℝ} (hu : Target P ε u)
    (hj : j ≤ N) (hr : Active d j ε η)
    (ha : PairBand.Ortho A) (he : A * Arc.G u N j = A) :
    Angle.mass (A * form L (down Z d) f * Arc.G u N j) ≤
      160^2 * (64*amplitude d (2*Angle.mass A)) * Jade.scale d ξ := by
  obtain ⟨Y,hy,hg,hm,h⟩ := capture ha (Arc.G_ortho u N j) he (form L (down Z d) f)
  have hd : 2 ≤ d := by have := hf.order; have := hf.pos; omega
  have ht := subspace hf hu hj hr Y hy hg 2 (by decide) hd
  rw [← h,conjugate]
  apply ((cost_one ha.short).frobenius _).trans
  rw [one_mul,Jade.form_mass]
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (Jade.scale_nn _ _)
  unfold amplitude
  gcongr

end LogRank.Skylark
