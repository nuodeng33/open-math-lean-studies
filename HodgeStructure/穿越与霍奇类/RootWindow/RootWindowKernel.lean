import RootWindowDerivative

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

theorem jets_kernel (h : Jet l r j w q) :
    LinearMap.range (r.domRestrict (LinearMap.ker l)) = LinearMap.ker w := by
  ext c
  rw [LinearMap.mem_ker,← roots_iff h c]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,z.property,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩

theorem second_order (h : Jet l r j w q) :
    LinearMap.range (l.comp q) = LinearMap.ker j := by
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply,h.relation,h.invisible,map_zero,neg_zero]
  · exact h.generate y

end RootWindow
