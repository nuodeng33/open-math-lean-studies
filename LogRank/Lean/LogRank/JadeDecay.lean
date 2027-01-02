module

public import LogRank.JadeCross
public import LogRank.ArcBandSlices

/-! Two physical bands receive a geometric discount in their later index, without integrating over a new flow. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


theorem bill_bound (d i j : ℕ) :
    bill d i j ≤ (16:ℝ)^i * 4^j * (16^d * √((d:ℝ)+1)) := by
  let x := (16:ℝ)^i * (16^d * √((d:ℝ)+1))
  have hx : x^2 = ((16:ℝ)^i)^2 * ((16^d)^2 * ((d:ℝ)+1)) := by
    unfold x
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have hy : ((4:ℝ)^j)^2 = 16^j := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [bill,← hx,← hy,mul_right_comm]
  change min _ _ ≤ x * (4:ℝ)^j
  rcases le_total x ((4:ℝ)^j) with h|h
  · apply (min_le_right _ _).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_left h (by unfold x; positivity)
  apply (min_le_left _ _).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_right h (by positivity)

def panel (u : Coef Z d) (N i j : ℕ) (L : ℝ) (f : Coef Z d) :=
  Arc.J u N i * form L (down Z d) f * Arc.J u N j

theorem panel_mass (u : Coef Z d) (N i j : ℕ) (L : ℝ) (f : Coef Z d) :
    Angle.mass (panel u N i j L f) ≤
      Angle.mass (Arc.G u N i * form L (down Z d) f * Arc.G u N j) := by
  let B := Arc.G u N i * form L (down Z d) f * Arc.G u N j
  have he : Arc.J u N i * B * Arc.J u N j = panel u N i j L f := by
    unfold B panel
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Arc.J_G _ _ le_rfl,
      Matrix.mul_assoc _ (Arc.G u N j),Arc.G_J _ _ le_rfl]
  rw [← he]
  have h := ((cost_one (Arc.J_short u N j)).right_mul zero_le_one (Arc.J u N i * B)).trans
    (mul_le_mul_of_nonneg_left ((cost_one (Arc.J_short u N i)).frobenius B) zero_le_one)
  simpa only [one_mul] using h

end LogRank.Jade
