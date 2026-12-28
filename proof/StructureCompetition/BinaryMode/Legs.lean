module

public import StructureCompetition.BinaryMode.Stationarity
public import StructureCompetition.BinaryMode.Projection

/-! Components on arbitrary binary frames, with orthogonality of selected and omitted rows. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k : ℕ} {T : Tensor m n} {D : Tensor k n}

def leg (n : ℕ) (x : Vec 2) : Vec n →L[ℝ] Domain n := TensorProduct.mkL ℝ (Vec 2) (Vec n) x

theorem leg_apply (x : Vec 2) (y : Vec n) : leg n x y = x ⊗ₜ[ℝ] y := rfl

def part (n : ℕ) (x : Vec 2) : Domain n →L[ℝ] Vec n := ContinuousLinearMap.adjoint (leg n x)

theorem part_inner (x : Vec 2) (z : Domain n) (y : Vec n) :
    ⟪part n x z,y⟫=⟪z,x ⊗ₜ[ℝ] y⟫ := row_inner (leg n x) z y

theorem part_apply (x u : Vec 2) (v : Vec n) :
    part n x (u ⊗ₜ[ℝ] v)=⟪x,u⟫ • v := by
  apply ext_inner_right ℝ
  intro y
  rw [part_inner,TensorProduct.inner_tmul,real_inner_smul_left,real_inner_comm x u]

theorem split_domain (b : OrthonormalBasis (Fin 2) ℝ (Vec 2)) (z : Domain n) :
    z=b 0 ⊗ₜ[ℝ] part n (b 0) z + b 1 ⊗ₜ[ℝ] part n (b 1) z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    rw [part_apply,part_apply,tmul_smul,tmul_smul,smul_tmul',smul_tmul',←add_tmul]
    exact congrArg (fun x : Vec 2 => x ⊗ₜ[ℝ] v) (binary_frame b u)
  | add x y hx hy =>
    rw [map_add,map_add,tmul_add,tmul_add]
    conv_lhs => rw [hx,hy]
    abel

theorem row_smul (T : Tensor m n) (c : ℝ) (u : Vec m) :
    row T (c • u)=c • row T u := map_smul _ _ _

theorem row_orthogonal (hn : 0<n) (hw : Whole T D) (h : ThirdOrder T)
    (u : Vec m) (v : Vec k) : ⟪row T u,row D v⟫=0 := by
  by_cases hu : u=0
  · subst u
    have he : row T 0=0 := map_zero _
    rw [he]
    exact inner_zero_left _
  by_cases hv : v=0
  · subst v
    have he : row D 0=0 := map_zero _
    rw [he]
    exact inner_zero_right _
  have hr := (row_order hn hw h (normalized hu) (normalized hv)).1
  rw [row_smul,row_smul,domain_inner_smul] at hr
  have hz : ⟪row T u,‖v‖⁻¹ • row D v⟫=‖v‖⁻¹*⟪row T u,row D v⟫ :=
    real_inner_smul_right (row T u) (row D v) ‖v‖⁻¹
  rw [hz] at hr
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left
    (inv_ne_zero (norm_ne_zero_iff.mpr hu)))).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hv))

theorem killed_D (hn : 0<n) (hw : Whole T D) (h : ThirdOrder T)
    (v : Vec k) : T (row D v)=0 := by
  apply ext_inner_left ℝ
  intro u
  rw [←row_inner,inner_zero_right,row_orthogonal hn hw h]

theorem killed_T (hn : 0<n) (hw : Whole T D) (h : ThirdOrder T)
    (u : Vec m) : D (row T u)=0 := by
  apply ext_inner_right ℝ
  intro v
  rw [←inner_row,inner_zero_left,row_orthogonal hn hw h]

end
end StructureCompetition.BinaryMode
