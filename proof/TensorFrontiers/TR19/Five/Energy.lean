module

public import StructureCompetition.BinaryMode.Core
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Two real slices with vanishing alternating product cost at most one output dimension per row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Five

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {A B : E →ₗ[ℝ] F}

def PencilBound (A B : E →ₗ[ℝ] F) : Prop :=
  ∀ (a b : ℝ) (x : E), ‖a • A x + b • B x‖ ^ 2 ≤ (a ^ 2 + b ^ 2) * ‖x‖ ^ 2

def Compatible (A B : E →ₗ[ℝ] F) : Prop :=
  ∀ x y, ⟪A x, B y⟫ = ⟪B x, A y⟫

omit [FiniteDimensional ℝ F] in
/-- A symmetric map on the range of A accounts for the projection of B to that range. -/
theorem diagonal_rows (h : Compatible A B) :
    ∃ e : OrthonormalBasis (Fin (finrank ℝ A.range)) ℝ A.range,
    ∀ i, ∃ t : ℝ, ∀ x, ⟪B x, (e i : F)⟫ = t * ⟪A x, (e i : F)⟫ := by
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    A.range_rangeRestrict
  have hr (v : A.range) : A (R v) = v :=
    congrArg (fun L : A.range →ₗ[ℝ] A.range => (L v : F)) hR
  let S : A.range →ₗ[ℝ] A.range :=
    A.range.orthogonalProjectionOnto.toLinearMap.comp (B.comp R)
  have hs : S.IsSymmetric := by
    intro u v
    change ⟪A.range.orthogonalProjectionOnto (B (R u)), v⟫ =
      ⟪u, A.range.orthogonalProjectionOnto (B (R v))⟫
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    simpa only [hr] using (h (R u) (R v)).symm
  let e := hs.eigenvectorBasis rfl
  refine ⟨e, fun i => ⟨hs.eigenvalues rfl i, fun x => ?_⟩⟩
  have he : S (e i) = hs.eigenvalues rfl i • e i := by
    simp [e]
  rw [← hr (e i), ← h, hr]
  have hproj := A.range.inner_orthogonalProjectionOnto_eq_of_mem_left (A.rangeRestrict x)
    (B (R (e i)))
  change ⟪A.rangeRestrict x, S (e i)⟫ = ⟪A x, B (R (e i))⟫ at hproj
  rw [← hproj,he,real_inner_smul_right]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem square_row_aux (L : E →ₗ[ℝ] F) (c : ℝ) (hb : ∀ x, ‖L x‖ ^ 2 ≤ c * ‖x‖ ^ 2)
    (hc : 0 ≤ c) {y : F} (hy : ‖y‖ = 1) {z : E} (hz : ⟪L z,y⟫ = ‖z‖ ^ 2) :
    ‖z‖ ^ 2 ≤ c := by
  by_cases h : z = 0
  · simpa [h] using hc
  have ha : ‖z‖ ^ 2 ≤ ‖L z‖ := by
    rw [← hz]
    simpa only [hy,mul_one] using real_inner_le_norm (L z) y
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
  rw [← sq]
  exact (pow_le_pow_left₀ (sq_nonneg _) ha 2).trans (hb z)

theorem line {ι : Type} [Fintype ι] (d : OrthonormalBasis ι ℝ E)
    (h : PencilBound A B) {y : F} (hy : ‖y‖ = 1)
    (a b : ℝ) (hp : 0 < a ^ 2 + b ^ 2)
    (hr : ∀ x, b * ⟪A x,y⟫ = a * ⟪B x,y⟫) :
    (∑ i, (⟪A (d i),y⟫ ^ 2 + ⟪B (d i),y⟫ ^ 2)) ≤ 1 := by
  let L := a • A + b • B
  let z := LinearMap.adjoint L y
  have hz : ⟪L z,y⟫ = ‖z‖ ^ 2 := by
    rw [← LinearMap.adjoint_inner_right]
    exact real_inner_self_eq_norm_sq z
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  refine le_trans (le_of_eq ?_) (square_row_aux L _ (h a b) hp.le hy hz)
  rw [← d.sum_sq_inner_right z, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show z = LinearMap.adjoint L y from rfl, LinearMap.adjoint_inner_right]
  change _ = ⟪a • A (d i) + b • B (d i), y⟫ ^ 2
  rw [inner_add_left, real_inner_smul_left,real_inner_smul_left]
  nlinarith only [congrArg (fun s : ℝ => s ^ 2) (sub_eq_zero.mpr (hr (d i)))]

theorem sector {ι : Type} [Fintype ι] (d : OrthonormalBasis ι ℝ E)
    (h : PencilBound A B) (W : Submodule ℝ F)
    (e : OrthonormalBasis (Fin (finrank ℝ W)) ℝ W)
    (hr : ∀ i, ∃ a b : ℝ, 0 < a ^ 2 + b ^ 2 ∧
      ∀ x, b * ⟪A x,(e i : F)⟫ = a * ⟪B x,(e i : F)⟫) :
    (∑ i, (‖W.orthogonalProjectionOnto (A (d i))‖ ^ 2 +
      ‖W.orthogonalProjectionOnto (B (d i))‖ ^ 2)) ≤ finrank ℝ W := by
  simp_rw [← e.sum_sq_inner_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => (1 : ℝ)) ?_).trans_eq ?_
  · intro i _
    obtain ⟨a,b,hp,he⟩ := hr i
    exact line d h (show ‖(e i : F)‖ = 1 from e.orthonormal.1 i) a b hp he
  simp

/-- A compatible pair of maps obeying the pencil inequality has total
Hilbert--Schmidt energy bounded by the dimension of its codomain. -/
theorem compatible_weight {ι : Type} [Fintype ι] (d : OrthonormalBasis ι ℝ E)
    (h : PencilBound A B) (hs : Compatible A B) :
    (∑ i, (‖A (d i)‖ ^ 2 + ‖B (d i)‖ ^ 2)) ≤ finrank ℝ F := by
  obtain ⟨e,he⟩ := diagonal_rows hs
  have hx := sector d h A.range e (by
    intro i
    obtain ⟨t,ht⟩ := he i
    exact ⟨1,t,by positivity,fun x => by rw [one_mul,ht x]⟩)
  have hy := sector d h A.rangeᗮ (stdOrthonormalBasis ℝ A.rangeᗮ) (by
    intro i
    refine ⟨0,1,by norm_num,fun x => ?_⟩
    rw [one_mul,zero_mul]
    exact (A.range.mem_orthogonal _).mp (Submodule.coe_mem _) _ ⟨x,rfl⟩)
  rw [← A.range.finrank_add_finrank_orthogonal,Nat.cast_add]
  apply le_trans _ (add_le_add hx hy)
  rw [← Finset.sum_add_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [Submodule.norm_sq_eq_add_norm_sq_projection (A (d i)) A.range,
    Submodule.norm_sq_eq_add_norm_sq_projection (B (d i)) A.range]
  ring

end TensorFrontiers.TR19.Five
