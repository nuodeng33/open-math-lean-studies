module

public import StructureCompetition.BinaryMode.Quadratic

/-! The mixed deficit factors through the second coordinate of a contact frame. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T : Tensor m n} {v : Vec n} {b : OrthonormalBasis (Fin 2) ℝ (Vec 2)}

theorem contact_inner_first (h : Contact T (b 0) v) (y : Vec n) :
    ⟪pencil T (b 0) v,pencil T (b 0) y⟫=(spectral T)^2*⟪v,y⟫ := by
  have bound (z : Vec n) : ‖pencil T (b 0) z‖^2 ≤ (spectral T)^2 * ‖z‖^2 := by
    have hb := slice_bound T (b 0) z
    rw [h.1,one_pow,mul_one] at hb
    exact hb
  exact saturated_inner bound (x := v) (by rw [pencil_apply,h.2.2,h.2.1,one_pow,mul_one]) y

theorem contact_inner_second (h : Contact T (b 0) v) :
    ⟪pencil T (b 0) v,pencil T (b 1) v⟫=0 := by
  let A := (pencil T).flip v
  have bound (x : Vec 2) : ‖A x‖^2 ≤ (spectral T)^2*‖x‖^2 := by
    have hb := slice_bound T x v
    rw [h.2.1,one_pow,mul_one] at hb
    exact hb
  have he : ‖A (b 0)‖^2=(spectral T)^2*‖b 0‖^2 := by
    change ‖T (b 0 ⊗ₜ[ℝ] v)‖^2=_
    rw [h.2.2,h.1,one_pow,mul_one]
  have hi := saturated_inner bound he (b 1)
  rw [b.orthonormal.2 (by decide : (0:Fin 2)≠1),mul_zero] at hi
  exact hi

def mixedRow (T : Tensor m n) (b : OrthonormalBasis (Fin 2) ℝ (Vec 2)) (v : Vec n) :
    Domain n →L[ℝ] ℝ :=
  (spectral T)^2 • innerSL ℝ (b 1 ⊗ₜ[ℝ] v) -
  (innerSL ℝ (pencil T (b 1) v)).comp T -
  innerSL ℝ (b 0 ⊗ₜ[ℝ] ContinuousLinearMap.adjoint (pencil T (b 1)) (pencil T (b 0) v))

theorem mixedRow_apply (x : Vec 2) (y : Vec n) :
    mixedRow T b v (x ⊗ₜ[ℝ] y) =
      (spectral T)^2*(⟪b 1,x⟫*⟪v,y⟫) - ⟪pencil T (b 1) v,pencil T x y⟫ -
        ⟪b 0,x⟫*⟪pencil T (b 0) v,pencil T (b 1) y⟫ := by
  change (spectral T)^2*⟪b 1 ⊗ₜ[ℝ] v,x ⊗ₜ[ℝ] y⟫ -
      ⟪pencil T (b 1) v,pencil T x y⟫ -
      ⟪b 0 ⊗ₜ[ℝ] ContinuousLinearMap.adjoint (pencil T (b 1)) (pencil T (b 0) v),x ⊗ₜ[ℝ] y⟫ = _
  rw [TensorProduct.inner_tmul,TensorProduct.inner_tmul,ContinuousLinearMap.adjoint_inner_left]

theorem binary_frame (b : OrthonormalBasis (Fin 2) ℝ (Vec 2)) (x : Vec 2) :
    x=⟪b 0,x⟫ • b 0 + ⟪b 1,x⟫ • b 1 := by
  simpa only [Fin.sum_univ_two,OrthonormalBasis.repr_apply_apply] using (b.sum_repr x).symm

theorem mixed_factor (h : Contact T (b 0) v) (x : Vec 2) (y : Vec n) :
    (spectral T)^2*‖x‖^2*⟪v,y⟫ - ⟪pencil T x v,pencil T x y⟫ =
      ⟪b 1,x⟫ * mixedRow T b v (x ⊗ₜ[ℝ] y) := by
  have hi : ⟪pencil T (b 0) v,pencil T x y⟫ =
      ⟪b 0,x⟫*((spectral T)^2*⟪v,y⟫) +
      ⟪b 1,x⟫*⟪pencil T (b 0) v,pencil T (b 1) y⟫ := by
    conv_lhs => rw [binary_frame b x,map_add,map_smul,map_smul]
    change ⟪pencil T (b 0) v,⟪b 0,x⟫ • pencil T (b 0) y + ⟪b 1,x⟫ • pencil T (b 1) y⟫ = _
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,contact_inner_first h]
  have e : ⟪pencil T x v,pencil T x y⟫ =
      ⟪b 0,x⟫*⟪pencil T (b 0) v,pencil T x y⟫ +
      ⟪b 1,x⟫*⟪pencil T (b 1) v,pencil T x y⟫ := by
    conv_lhs =>
      lhs
      rw [binary_frame b x,map_add,map_smul,map_smul]
    change ⟪⟪b 0,x⟫ • pencil T (b 0) v + ⟪b 1,x⟫ • pencil T (b 1) v,pencil T x y⟫ = _
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have hx := b.sum_sq_inner_right x
  rw [Fin.sum_univ_two] at hx
  rw [e,hi,←hx,mixedRow_apply]
  ring

end
end StructureCompetition.BinaryMode
