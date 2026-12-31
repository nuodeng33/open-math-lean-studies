import TorelliLattice
noncomputable section
namespace Torelli
open Module LinearMap Submodule

variable {P V : Type*} [AddCommGroup P] [Module ℚ P] [AddCommGroup V] [Module ℚ V]

variable {ι : Type*} {v : ι → V} {φ : ι → Module.Dual ℚ V}
  {R : Submodule ℚ (P →ₗ[ℚ] V)}

/-- Directed non-orthogonality of the generators. -/
def linked (v : ι → V) (φ : ι → Module.Dual ℚ V) (i j : ι) := φ j (v i) ≠ 0

theorem one_link {i j k : ι} (he : linked v φ j k)
    (h : normalized R ((φ k).smulRight (v k)))
    (hi : normalized R ((φ i).smulRight (v j))) :
    normalized R ((φ i).smulRight (v k)) := by
  intro a ha
  have z := h _ (hi a ha)
  let y := ((φ i).smulRight (v k)).comp a
  have eq : ((φ k).smulRight (v k)).comp (((φ i).smulRight (v j)).comp a) =
      (φ k (v j)) • y := by
    ext x
    simp only [y,comp_apply,smulRight_apply,map_smul,LinearMap.smul_apply,
      smul_comm (φ i (a x))]
  rw [eq] at z
  have w := R.smul_mem (φ k (v j))⁻¹ z
  rwa [inv_smul_smul₀ (show φ k (v j) ≠ 0 from he)] at w

theorem along_path (h : ∀ i, normalized R ((φ i).smulRight (v i)))
    {i j : ι} (p : Relation.ReflTransGen (linked v φ) i j) :
    normalized R ((φ i).smulRight (v j)) := by
  induction p with
  | refl => exact h i
  | tail _ he ih => exact one_link he (h _) ih

theorem any_output (h : ∀ i, normalized R ((φ i).smulRight (v i)))
    (connect : ∀ i j, Relation.ReflTransGen (linked v φ) i j)
    (hv : Submodule.span ℚ (Set.range v) = ⊤)
    (i : ι) (a : P →ₗ[ℚ] V) (ha : a ∈ R) (u : V) :
    ((φ i).comp a).smulRight u ∈ R := by
  have hu : u ∈ Submodule.span ℚ (Set.range v) := by rw [hv]; exact mem_top
  change (LinearMap.smulRightₗ ((φ i).comp a)) u ∈ R
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact along_path h (connect i j) a ha
  | zero => rw [map_zero]; exact R.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact R.smul_mem a hx

end Torelli
