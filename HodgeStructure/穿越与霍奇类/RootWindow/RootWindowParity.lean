import RootWindowShift

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

theorem linear_upper [FiniteDimensional k U]
    {D : Submodule k U} {X : Submodule k D} (hz : ∀ x : X, l x.val = 0)
    {N a b d s : ℕ}
    (hn : N = a+b+d+2*s)
    (hy : Module.finrank k D ≤ 2*a+b+d+3*s)
    (localize : Module.finrank k ((l.domRestrict D).range) + (b+d+s+1) ≤ N →
      ∃ degree : ℕ, 3 ∣ degree ∧ degree = 2^(b+d+s)) :
    Module.finrank k X ≤ N := by
  refine root_bound hn hy (composable hz) ?_
  intro h
  obtain ⟨_, he, rfl⟩ := localize h
  exact he

end RootWindow
