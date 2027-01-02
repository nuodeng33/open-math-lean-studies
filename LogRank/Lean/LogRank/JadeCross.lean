module

public import LogRank.JadeOperator

/-! Intersect the Hilbert–Schmidt estimate and the operator estimate on two nested spectral prefixes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


def bill (d i j : ℕ) :=
  min ((16:ℝ)^j) ((16^i)^2 * ((16^d)^2 * ((d:ℝ)+1)))

theorem Input.cross (a : Input m k L η ξ f P) (b : Target P η u)
    (h : Suits P η (Arc.G u N j)) {i : ℕ} (hi : i ≤ j) (hj : j ≤ N) :
    Angle.mass (Arc.G u N i * form L (down Z d) f * Arc.G u N j) ≤
      bill d i j * (40^2 * 32 * Jade.scale d ξ) := by
  have hd : 2 ≤ d := by have := a.pos; have := a.order; omega
  have he : Arc.G u N i * form L (down Z d) f * Arc.G u N j =
      Arc.G u N i * form L (down Z d * Arc.G u N j) f := by
    rw [form,form,transpose_mul,Arc.G_symm,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,← Matrix.mul_assoc _ _ (down Z d * Arc.G u N j),
      ← Matrix.mul_assoc _ _ (two f),← Matrix.mul_assoc _ _ (down Z d)ᵀ,Arc.G_nested' u N hi]
    simp only [Matrix.mul_assoc]
  have hc : 0 ≤ 40^2 * 32 * Jade.scale d ξ :=
    mul_nonneg (by norm_num) (scale_nn _ _)
  rw [bill,he,mul_comm (min _ _),mul_min_of_nonneg _ _ hc]
  refine le_min ?_ ?_
  · apply ((cost_one (Arc.G_short u N i)).frobenius _).trans
    rw [one_mul,form_mass]
    exact (a.prefix_read b hj (by decide) hd).trans_eq (by ring)
  exact ((a.operator h).right_mul hc _).trans
    (mul_le_mul_of_nonneg_left (prefix_mass b.small (hi.trans hj)) hc)

end LogRank.Jade
