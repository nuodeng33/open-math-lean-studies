module

public import TensorFrontiers.TR19.Five.Mirror

/-! The alternating contraction produces an odd vector field with two fixed orthogonality constraints. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Five

def field (e r : Vec 5) (A : M) : Vec 5 :=
  mirror (shift e A) (op A (mirror (shift e A) r))

theorem field_first (A : M) {e : Vec 5} (he : ‖e‖ = 1) (r : Vec 5) :
    ⟪field e r A,e⟫ = 0 := by
  rw [field, mirror_sym, op_alternating, mirror_axis he, inner_zero_right,neg_zero]

theorem field_second (A : M) (e r : Vec 5) :
    ⟪field e r A,r⟫ = 0 := by
  rw [field,mirror_sym]
  generalize mirror (shift e A) r = z
  linarith only [op_alternating A z z,real_inner_comm z (op A z)]

theorem field_neg (A : M) (e r : Vec 5) :
    field e r (-A) = -field e r A := by
  have ha : axis (-A) = axis A := by
    simpa using axis_smul (-1) A
  have hop (v : Vec 5) : op (-A) v = -op A v := by
    simpa using op_smul (-1) A v
  simp only [field,shift,ha,hop,map_neg]

theorem field_continuous (e r : Vec 5) : Continuous (field e r) := by
  have hw : Continuous (shift e) := axis_continuous.add (axis_continuous.norm.smul continuous_const)
  exact mirror_continuous hw (op_continuous continuous_id (mirror_continuous hw continuous_const))

theorem field_ne (A : M) (hk : kernel A ≠ 0) (e r : Vec 5) (he : ‖e‖ = 1)
    (hr : ‖r‖ = 1) (ho : ⟪r,e⟫ = 0) (hw : shift e A ≠ 0) :
    field e r A ≠ 0 := by
  let H := mirror (shift e A)
  intro hz
  have hq : op A (H r) = 0 := mirror_inj hw (hz.trans (map_zero H).symm)
  obtain ⟨a,ha⟩ := axis_line hk hq
  obtain ⟨b,hb⟩ := axis_line hk (mirror_axis he A)
  have hx : ⟪H r,H e⟫ = 0 := by
    unfold H
    rw [mirror_sym,mirror_sq,real_inner_smul_right,ho,mul_zero]
  change H e = _ at hb
  have hn (u : Vec 5) (hu : ‖u‖ = 1) {d : ℝ} (hd : H u = d • axis A) : d ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at hd
    have h := mirror_inj hw (hd.trans (map_zero H).symm)
    rw [h,norm_zero] at hu
    exact zero_ne_one hu
  rw [ha,hb,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at hx
  exact mul_ne_zero (hn _ hr ha) (mul_ne_zero (hn _ he hb)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (axis_ne hk)))) hx

end TensorFrontiers.TR19.Five
