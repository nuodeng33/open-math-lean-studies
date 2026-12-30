import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
namespace Sections
open LinearMap Module Submodule
noncomputable section
variable {K V W H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K H]

omit [FiniteDimensional K W] in
theorem map_rank (f : V →ₗ[K] W) (N : Submodule K V) :
    finrank K (N.map f) + finrank K (N ⊓ LinearMap.ker f : Submodule K V)=finrank K N := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.comp N.subtype)
  have hk : (LinearMap.ker (f.comp N.subtype)).map N.subtype = N ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  rw [LinearMap.range_comp,Submodule.range_subtype] at h
  rw [←hk,Submodule.finrank_map_subtype_eq]
  exact h

omit [FiniteDimensional K W] in
theorem onto_rank {f : V →ₗ[K] W} (h : Function.Surjective f) :
    finrank K W + finrank K (LinearMap.ker f) = finrank K V := by
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top] at he
  exact he

def lifts (f : V →ₗ[K] W) (d : V →ₗ[K] H) := (LinearMap.ker d).map f

omit [FiniteDimensional K H] [FiniteDimensional K W] in
theorem lost (f : V →ₗ[K] W) (d : V →ₗ[K] H) (h : Function.Surjective f) :
    finrank K W + finrank K ((LinearMap.ker f).map d) =
    finrank K (lifts f d) + finrank K (LinearMap.range d) := by
  have hu := map_rank d (LinearMap.ker f)
  have hv := map_rank f (LinearMap.ker d)
  rw [inf_comm] at hu
  unfold lifts
  have := onto_rank h
  have := d.finrank_range_add_finrank_ker
  omega

end
end Sections
