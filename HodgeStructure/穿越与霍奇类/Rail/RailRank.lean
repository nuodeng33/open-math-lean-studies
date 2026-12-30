import RailGrid

namespace QuiverTransport
open Module Finset
noncomputable section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable [FiniteDimensional K V]

def width (U : Submodule K V) := finrank K U

theorem image_kernel (U : Submodule K V) (A : V →ₗ[K] W) :
    width (U.map A) + width (U ⊓ A.ker) = width U := by
  have h := LinearMap.finrank_range_add_finrank_ker (A.comp U.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq U,Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

variable [FiniteDimensional K W]

theorem exchange_rank (U : Submodule K V) (A : V →ₗ[K] W) (Z : Submodule K W) :
    width (U ⊓ Z.comap A) + width (Z ⊔ U.map A) = width U + width Z := by
  have e : (U ⊓ Z.comap A) ⊓ A.ker = U ⊓ A.ker := by
    rw [inf_assoc]
    congr 1
    apply inf_eq_right.mpr
    intro x hx
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp hx]
    exact Z.zero_mem
  have h := image_kernel (U ⊓ Z.comap A) A
  rw [← Submodule.map_inf_eq_map_inf_comap,e] at h
  have h' := image_kernel U A
  have h'' := Submodule.finrank_sup_add_finrank_inf_eq (U.map A) Z
  rw [sup_comm] at h''
  unfold width at *
  omega

theorem strict_width {Y U : Submodule K V} (h : Y ≤ U)
    (hd : width Y = width U) : Y = U :=
  Submodule.eq_of_le_of_finrank_le h hd.ge

end
end QuiverTransport
