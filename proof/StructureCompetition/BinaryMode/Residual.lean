module

public import StructureCompetition.BinaryMode.TwinClamp

/-! Orthogonal removal of the selected high and low eigendirections. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι] {h l : ι → E} {p q : ι → ℝ}

def remainderOf (h l : ι → E) (x : E) :=
  adjust h (fun _ => 0) (adjust l (fun _ => 0) x)

theorem perpendicular_remainder (hh : Orthonormal ℝ h) (hl : Orthonormal ℝ l)
    (ho : ∀ i j, ⟪h i,l j⟫=0) (x : E) :
    (∀ i, ⟪h i,remainderOf h l x⟫=0) ∧ (∀ j, ⟪l j,remainderOf h l x⟫=0) := by
  constructor
  · intro i
    rw [remainderOf,adjust_orth hh,zero_mul]
  intro j
  rw [remainderOf,adjust_perp _ _ _ (fun i => (real_inner_comm _ _).trans (ho i j)),
    adjust_orth hl,zero_mul]

theorem remainder_image {A : E →L[ℝ] F}
    (hh : Orthonormal ℝ h) (hl : Orthonormal ℝ l) (ho : ∀ i j, ⟪h i,l j⟫=0)
    (hp : ∀ i y, ⟪A (h i),A y⟫=p i*⟪h i,y⟫)
    (hq : ∀ i y, ⟪A (l i),A y⟫=q i*⟪l i,y⟫) (x : E) :
    ‖A (remainderOf h l x)‖^2=‖A x‖^2 - ∑ i, q i*⟪l i,x⟫^2 - ∑ i, p i*⟪h i,x⟫^2 := by
  rw [remainderOf,split_rescaling_sq hh hl ho hp hq]
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_sub,neg_mul,one_mul,Finset.sum_neg_distrib]
  rw [←sub_eq_add_neg]

theorem remainder_sq (hh : Orthonormal ℝ h) (hl : Orthonormal ℝ l)
    (ho : ∀ i j, ⟪h i,l j⟫=0) (x : E) :
    ‖remainderOf h l x‖^2 = ‖x‖^2 - ∑ i, ⟪l i,x⟫^2 - ∑ i, ⟪h i,x⟫^2 := by
  have a (v : ι → E) (i) (y : E) :
      ⟪ContinuousLinearMap.id ℝ E (v i),ContinuousLinearMap.id ℝ E y⟫=(1:ℝ)*⟪v i,y⟫ :=
    (one_mul _).symm
  simpa only [ContinuousLinearMap.id_apply,one_mul] using
    remainder_image hh hl ho (a h) (a l) x

theorem remainder_inner (hh : Orthonormal ℝ h) (hl : Orthonormal ℝ l)
    (ho : ∀ i j, ⟪h i,l j⟫=0) (x : E) :
    ⟪remainderOf h l x,x⟫ = ‖remainderOf h l x‖^2 := by
  obtain ⟨hp,hm⟩ := perpendicular_remainder hh hl ho x
  have e1 (i) := (real_inner_comm _ _).trans (hp i)
  have e2 (i) := (real_inner_comm _ _).trans (hm i)
  rw [←real_inner_self_eq_norm_sq]
  conv_rhs =>
    rhs
    rw [remainderOf]
  rw [adjust_perp _ _ _ e1,adjust_perp _ _ _ e2]

end
end StructureCompetition.BinaryMode
