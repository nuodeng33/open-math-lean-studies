import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace IsoFrame

variable {R : Type*} [AddCommGroup R] [Module ℤ R] [Module.Free ℤ R] [Module.Finite ℤ R]

/-- Fewer homogeneous integral constraints than the rank leave a primitive solution. -/
theorem primitive_kernel {I : Type*} [Fintype I] (f : R →ₗ[ℤ] (I → ℤ))
    (hlt : Fintype.card I < Module.finrank ℤ R) :
    ∃ x : R, f x = 0 ∧ ∃ g : R →ₗ[ℤ] ℤ, g x = 1 := by
  have hn : LinearMap.ker f ≠ ⊥ := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [Module.finrank_pi] at hle
    exact hlt.not_ge hle
  let : Module ℤ (LinearMap.ker f) := (LinearMap.ker f).module
  let : Nontrivial (LinearMap.ker f) := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have split (x : R) : f (s (f.rangeRestrict x)) = f x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
  let p : R →ₗ[ℤ] LinearMap.ker f :=
    (LinearMap.id - s.comp f.rangeRestrict).codRestrict (LinearMap.ker f) (by
      intro x
      change f (x - s (f.rangeRestrict x)) = 0
      rw [map_sub, split, sub_self])
  have hp (u : LinearMap.ker f) : p u.val = u := by
    have hu : f.rangeRestrict u.val = 0 := Subtype.ext (LinearMap.mem_ker.mp u.property)
    apply Subtype.ext
    change u.val - s (f.rangeRestrict u.val) = u.val
    rw [hu, map_zero, sub_zero]
  let e := Module.Free.chooseBasis ℤ (LinearMap.ker f)
  obtain ⟨i⟩ := e.index_nonempty
  refine ⟨(e i).val, LinearMap.mem_ker.mp (e i).property, (e.coord i).comp p, ?_⟩
  rw [LinearMap.comp_apply, hp, Module.Basis.coord_apply, e.repr_self, Finsupp.single_eq_same]

/-- A primitive vector perpendicular to a short list, together with an integral dual. -/
theorem perpendicular_pair (B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ)
    (hB : ∀ x y, B x y = B y x) (hU : Function.Surjective B)
    {I : Type*} [Fintype I] (z : I → R) (hlt : Fintype.card I < Module.finrank ℤ R) :
    ∃ x y : R, B x y = 1 ∧ ∀ i, B x (z i) = 0 := by
  let f : R →ₗ[ℤ] (I → ℤ) := LinearMap.pi fun i => B (z i)
  obtain ⟨x, hx, g, hg⟩ := primitive_kernel f hlt
  obtain ⟨y, hy⟩ := hU g
  refine ⟨x, y, by rw [hB, hy, hg], ?_⟩
  intro i
  rw [hB]
  exact congrFun hx i

end IsoFrame
