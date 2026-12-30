import KSFinalCup

namespace KSFinal
noncomputable section

variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N]

namespace Forms

variable (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

include hc

theorem inv_skew : (C⁻¹).val.transpose = -(C⁻¹).val := by
  apply C.isUnit.mul_right_cancel
  have h := congrArg Matrix.transpose (Units.mul_inv C)
  rw [Matrix.transpose_mul, Matrix.transpose_one,hc,mul_neg] at h
  rw [neg_mul,Units.inv_mul,← h,neg_neg]

def adjoint (hc : C.val.transpose = -C.val) : Adjoint K (Square K N) where
  ρ :=
    { toFun := fun x => (C⁻¹).val * x.transpose * C.val
      map_add' := fun x y => by rw [Matrix.transpose_add,mul_add,add_mul]
      map_smul' := fun r x => by
        rw [Matrix.transpose_smul,mul_smul_comm,smul_mul_assoc,RingHom.id_apply] }
  involutive x := by
    change (C⁻¹).val * ((C⁻¹).val * x.transpose * C.val).transpose * C.val = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul,hc,inv_skew C hc,
      Matrix.transpose_transpose,mul_neg,neg_mul_neg,← mul_assoc,Units.inv_mul,
      one_mul,mul_assoc,Units.inv_mul,mul_one]
  reverse x y := by
    change (C⁻¹).val * (x*y).transpose * C.val =
      (C⁻¹).val * y.transpose * C.val * ((C⁻¹).val * x.transpose * C.val)
    rw [Matrix.transpose_mul]
    simp only [mul_assoc,Units.mul_inv_cancel_left]

theorem adjoint_val (x : Square K N) :
    (adjoint C hc).ρ x = (C⁻¹).val * x.transpose * C.val := rfl

theorem adjoint_fixed (x : Square K N) :
    (adjoint C hc).ρ x = x ↔ x.transpose * C.val = C.val * x := by
  rw [adjoint_val, mul_assoc]
  exact ⟨fun h => (Units.mul_inv_cancel_left C _).symm.trans (congrArg (C.val * ·) h),
    fun h => by rw [h, Units.inv_mul_cancel_left]⟩

theorem adjoint_trace (x : Square K N) :
    ((adjoint C hc).ρ x).trace = x.trace := by
  rw [adjoint_val, Matrix.trace_mul_comm, Units.mul_inv_cancel_left,Matrix.trace_transpose]

theorem skew_input (x : Square K N) (hx : (adjoint C hc).ρ x = x) :
    (x*(C⁻¹).val).transpose = -(x*(C⁻¹).val) := by
  rw [Matrix.transpose_mul, inv_skew C hc,neg_mul]
  have h := congrArg (· * (C⁻¹).val) hx
  rw [adjoint_val, mul_assoc, Units.mul_inv, mul_one] at h
  rw [h]

theorem skew_axis (x : Square K N) (hx : (adjoint C hc).ρ x = x) :
    (C.val * x).transpose = -(C.val*x) := by
  rw [Matrix.transpose_mul,hc,mul_neg,(adjoint_fixed C hc x).mp hx]

theorem contracted_axis (e x : Square K N) (he : (adjoint C hc).ρ e = e)
    (hx : (adjoint C hc).ρ x = x) :
    -((C⁻¹).val * contraction (halfWedge (C.val * e)) (x*(C⁻¹).val)) =
    (e*x).trace • e - (2:K) • (e*x*e) := by
  have hv : C.val * e * (x * (C⁻¹).val) = C.val * (e*x) * (C⁻¹).val := by
    simp only [mul_assoc]
  have ht : (C.val * (e*x) * (C⁻¹).val).trace = (e*x).trace := by
    rw [Matrix.trace_mul_comm,Units.inv_mul_cancel_left]
  rw [halfWedge_contract _ _ (skew_axis C hc e he) (skew_input C hc x hx),
      hv, ht,mul_add,mul_smul_comm,Units.inv_mul_cancel_left,
      mul_assoc _ (C⁻¹).val (C.val * e),Units.inv_mul_cancel_left,
      mul_assoc C.val (e*x) e, mul_add, Units.inv_mul_cancel_left, two_smul,
      neg_smul,neg_add,neg_neg,sub_eq_add_neg]

end Forms
end
end KSFinal
