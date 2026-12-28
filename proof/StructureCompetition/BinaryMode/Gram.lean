module

public import StructureCompetition.BinaryMode.Dimension

/-! The completed Gram operator differs from the identity by a symmetric product-null operator. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

section Gram
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

def gram (A : E →L[ℝ] F) : E →L[ℝ] E :=
  (ContinuousLinearMap.adjoint A).comp A

theorem gram_apply (A : E →L[ℝ] F) (x : E) : gram A x=row A (A x) := rfl

theorem gram_inner (A : E →L[ℝ] F) (x y : E) : ⟪gram A x,y⟫=⟪A x,A y⟫ :=
  row_inner A _ _

def offset (A : E →L[ℝ] F) (B : E →L[ℝ] G) : E →L[ℝ] E :=
  gram A + gram B - ContinuousLinearMap.id ℝ E

theorem offset_apply (A : E →L[ℝ] F) (B : E →L[ℝ] G) (x : E) :
    offset A B x = row A (A x)+row B (B x)-x := rfl

theorem offset_inner (A : E →L[ℝ] F) (B : E →L[ℝ] G) (x y : E) :
    ⟪offset A B x,y⟫=⟪A x,A y⟫+⟪B x,B y⟫-⟪x,y⟫ := by
  rw [offset_apply,inner_sub_left,inner_add_left,row_inner,row_inner]

def SymmetricOp (L : E →L[ℝ] E) := ∀ x y, ⟪L x,y⟫=⟪x,L y⟫

theorem offset_symm (A : E →L[ℝ] F) (B : E →L[ℝ] G) : SymmetricOp (offset A B) := by
  intro x y
  rw [real_inner_comm (offset A B y) x,offset_inner,offset_inner,real_inner_comm (A y),
    real_inner_comm (B y),real_inner_comm y x]

theorem offset_sq (A : E →L[ℝ] F) (B : E →L[ℝ] G) (x : E) :
    ⟪offset A B x,x⟫=‖A x‖^2+‖B x‖^2-‖x‖^2 := by
  rw [offset_inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

end Gram

variable {m n k : ℕ} {T : Tensor m n} {D : Tensor k n}

def NullProduct (L : Domain n →L[ℝ] Domain n) : Prop :=
  ∀ x y, ⟪L (x ⊗ₜ[ℝ] y),x ⊗ₜ[ℝ] y⟫=0

theorem offset_null (hw : Whole T D) : NullProduct (offset T D) := by
  intro x y
  exact (offset_sq T D _).trans (by rw [hw,TensorProduct.norm_tmul,mul_pow,sub_self])

theorem offset_inner_domain (T : Tensor m n) (D : Tensor k n) (z w : Domain n) :
    ⟪offset T D z,w⟫=⟪T z,T w⟫+⟪D z,D w⟫-⟪z,w⟫ :=
  offset_inner T D z w

end
end StructureCompetition.BinaryMode
