import KSFinalBalance

namespace KSFinal
noncomputable section
open Forms
variable {K N I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype N] [DecidableEq N]


namespace Energy

def frobenius (K N : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype N] [DecidableEq N] : Energy K (Square K N) where
  B := LinearMap.mk₂ K (fun x y : Square K N => (x.transpose * y).trace)
    (fun x y z => by rw [Matrix.transpose_add,add_mul,Matrix.trace_add])
    (fun r x y => by rw [Matrix.transpose_smul,smul_mul_assoc,Matrix.trace_smul])
    (fun x y z => by rw [mul_add,Matrix.trace_add])
    (fun r x y => by rw [mul_smul_comm,Matrix.trace_smul])
  symm x y := by
    change (x.transpose * y).trace = (y.transpose * x).trace
    rw [← Matrix.trace_transpose,Matrix.transpose_mul,Matrix.transpose_transpose]
  pos x hx := by
    change 0 < (x.transpose * x).trace
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
    have h : ¬∀ i j, x i j = 0 := fun e => hx (Matrix.ext e)
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨j,hij⟩ := not_forall.mp hi
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
    refine ⟨j,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ?_⟩
    exact ⟨i,Finset.mem_univ _,mul_self_pos.mpr hij⟩

theorem frobenius_val (x y : Square K N) :
    (frobenius K N).B x y = (x.transpose * y).trace := rfl

theorem frobenius_sq (x : Square K N) :
    (frobenius K N).sq x = ∑ i, ∑ j, (x i j)^2 := by
  rw [sq,frobenius_val]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,pow_two]
  exact Finset.sum_comm

theorem frobenius_left (e : Square K N) (h : e.transpose*e = 1) :
    (frobenius K N).similar (LinearMap.mulLeft K e) 1 := by
  intro x y
  change ((e*x).transpose * (e*y)).trace = 1 * _
  rw [Matrix.transpose_mul,mul_assoc,← mul_assoc e.transpose,h,one_mul,one_mul]
  rfl

theorem frobenius_right (e : Square K N) (h : e*e.transpose = 1) :
    (frobenius K N).similar (LinearMap.mulRight K e) 1 := by
  intro x y
  change ((x*e).transpose * (y*e)).trace = 1 * _
  rw [Matrix.transpose_mul,← mul_assoc,Matrix.trace_mul_comm _ e,mul_assoc,
    ← mul_assoc e,h,one_mul,one_mul]
  rfl

theorem frobenius_adj (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hi : (C⁻¹).val = C.val.transpose) :
    (frobenius K N).similar (adjoint C hc).ρ 1 := by
  have h1 : C.val * C.val.transpose = 1 := by rw [← hi,Units.mul_inv]
  have h2 : (C⁻¹).val.transpose * (C⁻¹).val = 1 := by rw [hi,Matrix.transpose_transpose,h1]
  intro x y
  have h3 (u v) : (frobenius K N).B (u*C.val) (v*C.val) = 1 * (frobenius K N).B u v :=
    frobenius_right _ h1 u v
  have h4 (u v) : (frobenius K N).B ((C⁻¹).val*u) ((C⁻¹).val*v) = 1 * (frobenius K N).B u v :=
    frobenius_left _ h2 u v
  rw [adjoint_val,adjoint_val,h3,h4,
    one_mul,one_mul,one_mul,frobenius_val,frobenius_val,Matrix.transpose_transpose,
    Matrix.trace_mul_comm,← Matrix.trace_transpose (y.transpose*x), Matrix.transpose_mul,
    Matrix.transpose_transpose]

end Energy

end
end KSFinal
