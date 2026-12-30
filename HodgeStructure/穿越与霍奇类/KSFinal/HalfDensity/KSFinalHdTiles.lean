import KSFinalHdCube

namespace KSFinal
namespace HalfDensity

open Finset

open Module
variable {I : Type*} (n a : I → ℕ)

abbrev Tiles (n a : I → ℕ) := ∀ i, Cube (Fin (a i) → ℚ) (n i)

noncomputable def total : Module.End ℚ (Tiles n a) where
  toFun x := fun i => raise (Fin (a i) → ℚ) (n i) (x i)
  map_add' := by intro x y; funext i; simp
  map_smul' := by intro m x; funext i; simp

noncomputable def split :
    LinearMap.ker (total n a) ≃ₗ[ℚ]
      (∀ i, LinearMap.ker (raise (Fin (a i) → ℚ) (n i))) where
  toFun x := fun i => ⟨x.val i,congrFun (LinearMap.mem_ker.mp x.property) i⟩
  invFun y := ⟨fun i => (y i).val,by
    apply LinearMap.mem_ker.mpr
    funext i
    exact LinearMap.mem_ker.mp (y i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I]
def lost : ℕ := ∑ i, (n i).choose (n i/2) * a i

theorem total_kernel : finrank ℚ (LinearMap.ker (total n a)) = lost n a := by
  rw [(split n a).finrank_eq,Module.finrank_pi_fintype]
  apply sum_congr rfl
  intro i _
  rw [cube_kernel,finrank_fin_fun]

theorem total_size : finrank ℚ (Tiles n a) = ∑ i, 2^(n i) * a i := by
  unfold Tiles
  rw [Module.finrank_pi_fintype]
  apply sum_congr rfl
  intro i _
  unfold Cube
  rw [Module.finrank_pi_fintype]
  simp

end HalfDensity
end KSFinal
