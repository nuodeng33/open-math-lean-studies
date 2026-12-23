module

public import StructureCompetition.BinaryForms.AbsolutePowers

/-! Mean-value formulas for one and two central differences, and differentiation under finite shifts. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {f g h : ℝ → ℝ}

theorem centered_derivative (hf : ∀ z, HasDerivAt f (g z) z) (v x : ℝ) :
    HasDerivAt (centered v f) (centered v g x) x := by
  have ha := (hf (x+v)).comp x ((hasDerivAt_id' x).add_const v)
  have hb := (hf (x-v)).comp x ((hasDerivAt_id' x).sub_const v)
  rw [mul_one] at ha hb
  exact (ha.sub hb).div_const 2

theorem paired_derivative (hf : ∀ z, HasDerivAt f (g z) z) (V : List ℝ) (x : ℝ) :
    HasDerivAt (paired V f) (paired V g x) x := by
  induction V generalizing x with
  | nil => exact hf x
  | cons v V ih => exact centered_derivative (centered_derivative ih v) _ _

theorem centered_mvt (hf : ∀ z, HasDerivAt f (g z) z) (v x : ℝ) :
    ∃ y, |y-x|≤|v| ∧ centered v f x=v*g y := by
  let a (t : ℝ) := x+t*v
  have ha (t) : HasDerivAt a v t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const v).const_add x
  have hd (t) : HasDerivAt (fun t => f (a t)) (g (a t)*v) t := (hf _).comp _ (ha t)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ (by norm_num : (-1:ℝ)<1)
    (fun _ _ => (hd _).continuousAt.continuousWithinAt) (fun _ _ => hd _)
  refine ⟨a t,?_,?_⟩
  · rw [show a t-x=t*v by unfold a;ring,abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
      (abs_nonneg v)).trans_eq (one_mul _)
  rw [show a 1=x+v by unfold a;ring,show a (-1)=x-v by unfold a;ring,
    show (1:ℝ)- -1=2 by norm_num] at he
  rw [centered,←he,mul_comm]

theorem double_mvt (hf : ∀ z, HasDerivAt f (g z) z) (hg : ∀ z, HasDerivAt g (h z) z)
    (v x : ℝ) :
    ∃ y, |y-x|≤2*|v| ∧ centered v (centered v f) x=v^2*h y := by
  obtain ⟨u,hu,he⟩ := centered_mvt (centered_derivative hf v) v x
  obtain ⟨y,hy,hh⟩ := centered_mvt hg v u
  exact ⟨y,by linarith only [hu,hy,abs_sub_le y u x],by rw [he,hh,sq,mul_assoc]⟩

end
end StructureCompetition.BinaryForms
