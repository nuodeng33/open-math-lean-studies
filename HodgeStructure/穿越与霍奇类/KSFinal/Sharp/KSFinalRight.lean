import KSFinalInternal
import KSFinalCostLaw

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]


def rightMatrix (v : Module.Basis J K (even Q)) (t : even Q) : Matrix J J K :=
  LinearMap.toMatrixAlgEquiv v (LinearMap.mulRight K t)

variable (v : Module.Basis J K (even Q))

theorem right_multiply (s t : even Q) :
    rightMatrix v s * rightMatrix v t = rightMatrix v (t*s) := by
  rw [rightMatrix,rightMatrix,rightMatrix,← map_mul]
  apply congrArg (LinearMap.toMatrixAlgEquiv v)
  apply LinearMap.ext
  intro x
  exact mul_assoc x t s

theorem right_one : rightMatrix v 1 = 1 := by
  have h : LinearMap.mulRight K (1 : even Q) = 1 := by
    apply LinearMap.ext
    intro x
    exact mul_one x
  rw [rightMatrix,h,map_one]

theorem right_neg (s : even Q) : rightMatrix v (-s) = -rightMatrix v s := by
  rw [rightMatrix,rightMatrix,← map_neg]
  apply congrArg (LinearMap.toMatrixAlgEquiv v)
  apply LinearMap.ext
  intro x
  exact mul_neg x s

theorem right_anti (s t : even Q) (h : s.val*t.val = -(t.val*s.val)) :
    rightMatrix v t * rightMatrix v s = -(rightMatrix v s * rightMatrix v t) := by
  have hs : s*t = -(t*s) := Subtype.ext h
  rw [right_multiply,right_multiply,hs,right_neg]

variable [Invertible (2:K)]

theorem right_unit (s : even Q) (h : IsUnit s.val) : IsUnit (rightMatrix v s) := by
  obtain ⟨b,hb,hb'⟩ := isUnit_iff_exists.mp h
  have hn : involute b = b := by
    apply h.mul_left_cancel
    have hh := congrArg involute hb
    rw [map_mul,involute_eq_of_mem_even s.property,map_one] at hh
    exact hh.trans hb.symm
  let t : even Q := ⟨b,involute_fixed_even hn⟩
  rw [isUnit_iff_exists]
  refine ⟨rightMatrix v t,?_,?_⟩
  · rw [right_multiply,show t*s=1 from Subtype.ext hb',right_one]
  · rw [right_multiply,show s*t=1 from Subtype.ext hb,right_one]

theorem right_commute (u : M) (t : even Q) (ht : t.val * ι Q u = ι Q u * t.val) (x : M) :
    LinearMap.toMatrixAlgEquiv v (act Q u x) * rightMatrix v t =
      rightMatrix v t * LinearMap.toMatrixAlgEquiv v (act Q u x) := by
  rw [rightMatrix,← map_mul,← map_mul]
  apply congrArg (LinearMap.toMatrixAlgEquiv v)
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change (act Q u x (y*t)).val = (act Q u x y).val*t.val
  rw [act_val,act_val,Subalgebra.coe_mul]
  simp only [mul_assoc,ht]

theorem right_anticommute (u : M) (t : even Q) (ht : t.val * ι Q u = -(ι Q u * t.val)) (x : M) :
    LinearMap.toMatrixAlgEquiv v (act Q u x) * rightMatrix v t =
      -(rightMatrix v t * LinearMap.toMatrixAlgEquiv v (act Q u x)) := by
  rw [rightMatrix,← map_mul,← map_mul,← map_neg]
  apply congrArg (LinearMap.toMatrixAlgEquiv v)
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change (act Q u x (y*t)).val = -((act Q u x y).val*t.val)
  rw [act_val,act_val,Subalgebra.coe_mul]
  simp only [mul_assoc,ht,mul_neg]

omit [Invertible (2:K)] in
theorem right_adjoint_pair (h s t : even Q) (hst : h.val * reverse s.val = t.val * h.val)
    (x y : even Q) : pairing h (x*s) y = pairing h x (y*t) := by
  rw [pairing_val,pairing_val,Subalgebra.coe_mul,Subalgebra.coe_mul,reverse.map_mul]
  simp only [mul_assoc]
  rw [regularTrace_cyclic (reverse s.val)]
  simp only [mul_assoc,hst]

omit [Invertible (2:K)] in
theorem right_transpose (h s t : even Q) (hst : h.val * reverse s.val = t.val * h.val) :
    (rightMatrix v s).transpose * LinearMap.BilinForm.toMatrix v (pairing h) =
      LinearMap.BilinForm.toMatrix v (pairing h) * rightMatrix v t := by
  change (LinearMap.toMatrix v v (LinearMap.mulRight K s)).transpose * _ =
    _ * LinearMap.toMatrix v v (LinearMap.mulRight K t)
  rw [← LinearMap.BilinForm.toMatrix_compLeft,← LinearMap.BilinForm.toMatrix_compRight]
  apply congrArg (LinearMap.BilinForm.toMatrix v)
  apply LinearMap.ext
  intro x
  exact LinearMap.ext (right_adjoint_pair h s t hst x)

end
end KSFinal
