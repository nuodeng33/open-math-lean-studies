module

public import TensorFrontiers.TR19.Five.Orientation

/-! An unnormalized reflection aligns the kernel axis without division. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Five

/-- A scalar multiple of Householder reflection. -/
def mirror (w : Vec 5) : Vec 5 →ₗ[ℝ] Vec 5 where
  toFun x := ‖w‖ ^ 2 • x - (2 * ⟪w,x⟫) • w
  map_add' := by
    intro x y
    simp only [inner_add_right,mul_add,add_smul,smul_add]
    abel
  map_smul' := by
    intro a x
    simp only [real_inner_smul_right, RingHom.id_apply, smul_sub,smul_smul]
    rw [mul_comm (‖w‖ ^ 2) a,mul_left_comm 2 a]

theorem mirror_sym (w x y : Vec 5) :
    ⟪mirror w x,y⟫ = ⟪x,mirror w y⟫ := by
  simp only [mirror,LinearMap.coe_mk,AddHom.coe_mk,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm w x]
  ring

theorem mirror_sq (w x : Vec 5) :
    mirror w (mirror w x) = (‖w‖ ^ 2 * ‖w‖ ^ 2) • x := by
  simp only [mirror,LinearMap.coe_mk,AddHom.coe_mk,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  module

theorem mirror_inj {w : Vec 5} (hw : w ≠ 0) : Function.Injective (mirror w) := by
  intro x y h
  have he := congrArg (mirror w) h
  rw [mirror_sq,mirror_sq] at he
  have hn : ‖w‖ ^ 2 * ‖w‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.mpr hw
    positivity
  rw [← sub_eq_zero, ← smul_sub] at he
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hn)

def shift (e : Vec 5) (A : M) := axis A + ‖axis A‖ • e

theorem mirror_axis {e : Vec 5} (he : ‖e‖ = 1) (A : M) :
    op A (mirror (shift e A) e) = 0 := by
  have h : ‖shift e A‖ ^ 2 = (2 * ⟪shift e A,e⟫) * ‖axis A‖ := by
    rw [shift,norm_add_sq_real,norm_smul,inner_add_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,he,Real.norm_eq_abs,abs_norm]
    ring
  change op A (‖shift e A‖ ^ 2 • e - (2 * ⟪shift e A,e⟫) • shift e A) = 0
  rw [h, ← smul_smul,← smul_sub]
  have h₁ : ‖axis A‖ • e - shift e A = -axis A := by unfold shift; abel
  rw [h₁,map_smul,map_neg,op_axis,neg_zero,smul_zero]

theorem mirror_continuous {ι : Type} [TopologicalSpace ι] {w x : ι → Vec 5}
    (hw : Continuous w) (hx : Continuous x) :
    Continuous fun t => mirror (w t) (x t) := by
  change Continuous fun t => ‖w t‖ ^ 2 • x t - (2 * ⟪w t,x t⟫) • w t
  fun_prop

end TensorFrontiers.TR19.Five
