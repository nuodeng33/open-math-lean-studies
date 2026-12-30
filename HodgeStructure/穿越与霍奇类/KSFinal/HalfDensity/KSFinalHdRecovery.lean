import KSFinalHdTiles

namespace KSFinal
namespace HalfDensity

open Finset

open Module
variable {E F I : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℚ E] [Module ℚ F]
    [FiniteDimensional ℚ E] [Fintype I]

/-- A disjoint-block measurement. The row and column bases may depend
on the tested functional. No dimension estimate is an input. -/
def Measured (e : F) (C : E → E → F) (n a : I → ℕ) :=
  ∀ ξ : Module.Dual ℚ F, ξ ≠ 0 → ξ e = 0 →
    ∃ (l : E ≃ₗ[ℚ] Tiles n a) (p : Tiles n a ≃ₗ[ℚ] Module.Dual ℚ E),
      ∀ x y, p (total n a (l x)) y = ξ (C x y)

omit [FiniteDimensional ℚ E] in
theorem operator_nullity (n a : I → ℕ) (l : E ≃ₗ[ℚ] Tiles n a)
    (p : Tiles n a ≃ₗ[ℚ] Module.Dual ℚ E) :
    finrank ℚ (LinearMap.ker (p.toLinearMap.comp ((total n a).comp l.toLinearMap))) =
      lost n a := by
  have e : (LinearMap.ker (p.toLinearMap.comp ((total n a).comp l.toLinearMap))).map
      l.toLinearMap = LinearMap.ker (total n a) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change p (total n a (l y)) = 0 at hy
      exact p.injective (hy.trans (map_zero p).symm)
    intro h
    refine ⟨l.symm x,?_,l.apply_symm_apply x⟩
    change p (total n a (l (l.symm x))) = 0
    rw [l.apply_symm_apply,LinearMap.mem_ker.mp h,map_zero]
  rw [← total_kernel,← e,LinearEquiv.finrank_map_eq]

theorem recover {n a : I → ℕ} (U V : Subspace ℚ E) (e : F) (C : E → E → F)
    (g : Measured e C n a)
    (h : finrank ℚ E + lost n a < finrank ℚ U + finrank ℚ V) :
    Submodule.span ℚ (supplied U V e C) = ⊤ := by
  refine fill U V e C _ ?_ h
  intro ξ nz z
  obtain ⟨l,p,r⟩ := g ξ nz z
  exact ⟨_,r,(operator_nullity n a l p).le⟩

theorem generated {n a : I → ℕ} (U : Subspace ℚ E) (A : Subspace ℚ F)
    (e : F) (C : E → E → F) (g : Measured e C n a)
    (he : e ∈ A) (hC : ∀ x ∈ U, ∀ y ∈ U, C x y ∈ A)
    (h : finrank ℚ E + lost n a < 2 * finrank ℚ U) :
    A = ⊤ := by
  apply top_unique
  rw [← recover U U e C g (by omega)]
  apply Submodule.span_le.mpr
  rintro z (rfl|⟨x,u,y,v,rfl⟩)
  · exact he
  exact hC x u y v

end HalfDensity
end KSFinal
