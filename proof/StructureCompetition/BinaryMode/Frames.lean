module

public import StructureCompetition.BinaryMode.Contacts
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Isometric inclusions and two-slice coordinates on full tensors. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ}

section Isometries
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def isoOfDim (h : finrank ℝ E = finrank ℝ F) : E ≃ₗᵢ[ℝ] F :=
  (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr h)

abbrev Pair (E F : Type*) := WithLp 2 (E × F)

theorem dim_pair (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] :
    finrank ℝ (Pair E F) = finrank ℝ E + finrank ℝ F :=
  (WithLp.linearEquiv 2 ℝ (E × F)).finrank_eq.trans finrank_prod

def includeFirst (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] : E →ₗᵢ[ℝ] Pair E F where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (E × F)).symm.toLinearMap.comp (LinearMap.inl ℝ E F)
  norm_map' x := by
    change ‖WithLp.toLp 2 (x,(0:F))‖ = _
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp

def includeOfDim (h : finrank ℝ E ≤ finrank ℝ F) : E →ₗᵢ[ℝ] F :=
  let G := Vec (finrank ℝ F - finrank ℝ E)
  let e : Pair E G ≃ₗᵢ[ℝ] F := isoOfDim (by
    rw [dim_pair,finrank_vec,Nat.add_sub_of_le h])
  e.toLinearIsometry.comp (includeFirst E G)

end Isometries

def includeVec (h : n ≤ m) : Vec n →ₗᵢ[ℝ] Vec m :=
  includeOfDim (by rwa [finrank_vec,finrank_vec])

def combineMap (A B : Vec n →ₗ[ℝ] Vec m) : Vec 2 →ₗ[ℝ] Vec n →ₗ[ℝ] Vec m where
  toFun x := x 0 • A + x 1 • B
  map_add' u v := by
    change (u 0 + v 0) • A + (u 1 + v 1) • B = _
    rw [add_smul,add_smul]
    abel
  map_smul' t u := by
    change (t * u 0) • A + (t * u 1) • B = t • (u 0 • A + u 1 • B)
    rw [smul_add,mul_smul,mul_smul]

def combine (A B : Vec n →ₗ[ℝ] Vec m) : Tensor m n :=
  (TensorProduct.lift (combineMap A B)).toContinuousLinearMap

theorem combine_apply (A B : Vec n →ₗ[ℝ] Vec m) (x : Vec 2) (y : Vec n) :
    combine A B (x ⊗ₜ[ℝ] y) = x 0 • A y + x 1 • B y :=
  TensorProduct.lift.tmul x y

theorem binary_sq (x : Vec 2) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]

theorem combine_sq (A B : Vec n →ₗ[ℝ] Vec m) (x : Vec 2) (y : Vec n)
    (h : ⟪A y, B y⟫ = 0) :
    ‖combine A B (x ⊗ₜ[ℝ] y)‖^2 = x 0 ^ 2 * ‖A y‖^2 + x 1 ^ 2 * ‖B y‖^2 := by
  rw [combine_apply, norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h]
  simp [norm_smul,mul_pow,Real.norm_eq_abs]

theorem combine_orthogonal (A B : Vec n →ₗᵢ[ℝ] Vec m)
    (h : ∀ y, ⟪A y,B y⟫=0) :
    OrthogonalMultiplication (combine A.toLinearMap B.toLinearMap) := by
  intro x y
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [combine_sq _ _ _ _ (h y),mul_pow,binary_sq]
  simp [add_mul]

end
end StructureCompetition.BinaryMode
