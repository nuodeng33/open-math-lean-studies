module

public import LogRank.GeneratorLower

/-!
The simultaneous choice cannot include a nonzero column.
The distinction persists even on very small tables and has no
implication that the communication problem on them is hard.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Matrix Submodule
variable {X Y : Type} [Fintype X] {f : X → Y → Bool} {U : Space X} {y : Y}

theorem dot_ann {z : X → ℝ} (hz : z ∈ ann U) {v : X → ℝ} (hv : v ∈ U) :
    v ⬝ᵥ z = 0 := by
  let L : (X → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => w ⬝ᵥ z
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  have h : U ≤ L.ker := by
    apply (coords_span U).ge.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (show coords U i ⬝ᵥ z = 0 from congrFun (LinearMap.mem_ker.mp hz) i)
  exact h hv

theorem cut_vanishes (hy : (bitMatrix f).col y ∈ U) {w : Y → ℝ} (hw : w ∈ cut f U) :
    w y = 0 := by
  obtain ⟨z,hz,rfl⟩ := hw
  exact dot_ann hz hy

theorem no_column (h : Generates (cut f U) (columns (Function.swap f)))
    (hy : (bitMatrix f).col y ∈ U) : (bitMatrix f).col y = 0 := by
  have hz : cut f U * columns (Function.swap f) ≤
      LinearMap.ker (LinearMap.proj y : (Y → ℝ) →ₗ[ℝ] ℝ) := by
    apply Submodule.mul_le.mpr
    intro w hw v _
    change w y * v y = 0
    rw [cut_vanishes hy hw,zero_mul]
  have hk := (columns_square (Function.swap f)).trans
    ((show cut f U * columns (Function.swap f) =
      columns (Function.swap f) * columns (Function.swap f) from h).ge.trans hz)
  funext x
  exact hk (original_row f x)

theorem forced_zero (h : Generates (cut f U) (columns (Function.swap f)))
    {s : Set Y} (hu : U = Submodule.span ℝ ((bitMatrix f).col '' s)) : U = ⊥ := by
  refine le_bot_iff.mp ?_
  apply hu.le.trans
  apply span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  exact no_column h (hu.ge (subset_span (Set.mem_image_of_mem _ hy)))

end LogRank.Paired
