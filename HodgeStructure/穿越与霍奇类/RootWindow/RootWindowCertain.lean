import RootWindowParity

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

theorem impossible [FiniteDimensional k U]
    {D : Submodule k U} {X : Submodule k D} (hz : ∀ x : X, l x.val = 0)
    {N a b d s j : ℕ}
    (hn : N = a+b+d+2*s)
    (hy : Module.finrank k D ≤ 2*a+b+d+3*s)
    (localize : Module.finrank k ((l.domRestrict D).range) + (b+d+s+1) ≤ N →
      ∃ degree : ℕ, 3 ∣ degree ∧ degree = 2^(b+d+s))
    (hj : 0 < j) (large : N+j ≤ Module.finrank k X) : False := by
  have := linear_upper hz hn hy localize
  omega

end RootWindow
