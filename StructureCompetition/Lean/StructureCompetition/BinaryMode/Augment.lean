module

public import StructureCompetition.BinaryMode.MixedBound
public import StructureCompetition.BinaryMode.Blocks

/-! Attach a row that both preserves the bound and removes the selected column deficit. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T : Tensor m n} {v : Vec n}
  {b : OrthonormalBasis (Fin 2) ℝ (Vec 2)}

def extraRow (T : Tensor m n) (b : OrthonormalBasis (Fin 2) ℝ (Vec 2)) (v : Vec n) :
    Domain n →L[ℝ] ℝ :=
  (Real.sqrt (remaining T b v))⁻¹ • mixedRow T b v

theorem extraRow_sq (x : Vec 2) (y : Vec n) (h : Contact T (b 0) v) :
    ‖extraRow T b v (x ⊗ₜ[ℝ] y)‖^2 =
      (remaining T b v)⁻¹ * (mixedRow T b v (x ⊗ₜ[ℝ] y))^2 := by
  change ‖(Real.sqrt (remaining T b v))⁻¹ * mixedRow T b v (x ⊗ₜ[ℝ] y)‖^2 = _
  rw [Real.norm_eq_abs,sq_abs,mul_pow,inv_pow,Real.sq_sqrt (remaining_nonneg h)]

def augmented (T : Tensor m n) (b : OrthonormalBasis (Fin 2) ℝ (Vec 2)) (v : Vec n) :=
  stack T (extraRow T b v)

theorem augmented_bound (h : Contact T (b 0) v) :
    ProductBound (augmented T b v) ((spectral T)^2) := by
  intro x y
  rw [augmented,stack_sq,extraRow_sq x y h]
  rcases (remaining_nonneg h).eq_or_lt with hz|hp
  · rw [←hz,inv_zero,zero_mul,add_zero]
    exact slice_bound T x y
  have he := (inv_mul_le_iff₀ hp).mpr (mixed_bound h x y)
  rw [pencil_apply] at he
  linarith only [he]

theorem augmented_exact (h : Contact T (b 0) v) (x : Vec 2) :
    ‖pencil (augmented T b v) x v‖^2 = (spectral T)^2 * ‖x‖^2 := by
  rw [pencil_apply,augmented,stack_sq,extraRow_sq x v h,mixed_on_axis h]
  have gap := axis_gap h x
  rw [pencil_apply] at gap
  have eq : (remaining T b v)⁻¹ * (⟪b 1,x⟫ * remaining T b v)^2 =
      ⟪b 1,x⟫^2 * remaining T b v := by
    by_cases hz : remaining T b v=0
    · simp [hz]
    field_simp
  rw [eq]
  linarith only [gap]

theorem augmented_reduce (h : Contact T (b 0) v) (x : Vec 2) (y : Vec n) :
    (spectral T)^2 * ‖x‖^2 * ‖y-⟪v,y⟫ • v‖^2 -
      ‖augmented T b v (x ⊗ₜ[ℝ] (y-⟪v,y⟫ • v))‖^2 =
    (spectral T)^2 * ‖x‖^2 * ‖y‖^2 - ‖augmented T b v (x ⊗ₜ[ℝ] y)‖^2 :=
  remove_saturated (augmented_bound h) x h.2.1 (augmented_exact h x) y ⟪v,y⟫

end
end StructureCompetition.BinaryMode
