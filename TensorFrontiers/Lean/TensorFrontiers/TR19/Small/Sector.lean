module

public import TensorFrontiers.TR19.Small.Linear
public import TensorFrontiers.TR19.Small.Radical

/-! Subspace restrictions bound the total energy of two rectangular slices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Small


open Five

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Parseval on a subspace and its orthogonal complement. -/
theorem split_mass {ι κ δ : Type} [Fintype ι] [Fintype κ] [Fintype δ]
    (A : E →ₗ[ℝ] F) (d : OrthonormalBasis ι ℝ E)
    (W : Submodule ℝ E) (e : OrthonormalBasis κ ℝ W)
    (f : OrthonormalBasis δ ℝ Wᗮ) :
    (∑ i, ‖A (d i)‖ ^ 2) =
      (∑ i, ‖A (e i : E)‖ ^ 2) + (∑ i, ‖A (f i : E)‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ F
  have h (y : F) : (∑ i, ⟪A (d i),y⟫ ^ 2) =
      (∑ i, ⟪A (e i : E),y⟫ ^ 2) + (∑ i, ⟪A (f i : E),y⟫ ^ 2) := by
    simp_rw [← LinearMap.adjoint_inner_right, d.sum_sq_inner_right]
    rw [Submodule.norm_sq_eq_add_norm_sq_projection _ W, ← e.sum_sq_inner_right,
      ← f.sum_sq_inner_right]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp_rw [← b.sum_sq_inner_left]
  rw [Finset.sum_comm]
  simp_rw [h,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

theorem restrict_bound {ι : Type} [Fintype ι] {A B : E →ₗ[ℝ] F}
    (h : PencilBound A B) (d : OrthonormalBasis ι ℝ E)
    (W : Submodule ℝ E) (hs : ∀ x ∈ W, ∀ y ∈ W, ⟪A x, B y⟫ = ⟪B x, A y⟫) :
    (∑ i, ‖A (d i)‖ ^ 2) + (∑ i, ‖B (d i)‖ ^ 2) ≤
      finrank ℝ F + 2 * (finrank ℝ Wᗮ : ℝ) := by
  let e := stdOrthonormalBasis ℝ W
  let f := stdOrthonormalBasis ℝ Wᗮ
  have h₁ : PencilBound (A.comp W.subtype) (B.comp W.subtype) := fun a b x =>
    h a b x
  have h₂ : Compatible (A.comp W.subtype) (B.comp W.subtype) := fun x y =>
    hs _ x.property _ y.property
  have hu := compatible_weight e h₁ h₂
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,Finset.sum_add_distrib] at hu
  have hv : (∑ i, ‖A (f i : E)‖ ^ 2) + (∑ i, ‖B (f i : E)‖ ^ 2) ≤
      2 * (finrank ℝ Wᗮ : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => (2 : ℝ)) ?_).trans_eq ?_
    · intro i _
      have hn : ‖(f i : E)‖ = 1 := f.orthonormal.1 i
      have hA : ‖A (f i : E)‖ ^ 2 ≤ 1 := by simpa [hn] using h 1 0 (f i)
      have hB : ‖B (f i : E)‖ ^ 2 ≤ 1 := by simpa [hn] using h 0 1 (f i)
      linarith only [hA,hB]
    simp [mul_comm]
  rw [split_mass A d W e f,split_mass B d W e f]
  linarith only [hu,hv]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
def alternating (A B : E →ₗ[ℝ] F) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y => ⟪A x, B y⟫ - ⟪B x, A y⟫)
    (by intros; simp [inner_add_left];ring)
    (by intros; simp [real_inner_smul_left,mul_sub])
    (by intros; simp [inner_add_right];ring)
    (by intros; simp [real_inner_smul_right,mul_sub])

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem alternating_alt (A B : E →ₗ[ℝ] F) : (alternating A B).IsAlt := by
  intro x
  exact sub_eq_zero.mpr (real_inner_comm (B x) (A x))

end TensorFrontiers.TR19.Small
