import RootWindowSquare

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

theorem composable [FiniteDimensional k U]
    {D : Submodule k U} {X : Submodule k D} (hz : ∀ x : X, l x.val = 0) :
    Module.finrank k ((l.domRestrict D).range) + Module.finrank k X ≤
      Module.finrank k D := by
  have h : X ≤ LinearMap.ker (l.domRestrict D) :=
    fun x hx => LinearMap.mem_ker.mpr (hz ⟨x,hx⟩)
  exact (Nat.add_le_add_left (Submodule.finrank_mono h) _).trans
    (l.domRestrict D).finrank_range_add_finrank_ker.le

end RootWindow
