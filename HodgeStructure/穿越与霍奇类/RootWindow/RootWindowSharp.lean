import RootWindowPrice

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

theorem sharp_support [FiniteDimensional k U]
    {D : Submodule k U} {X : Submodule k D} (hz : ∀ x : X, l x.val = 0)
    {N a b d s : ℕ}
    (hn : N = a+b+d+2*s)
    (hy : Module.finrank k D ≤ 2*a+b+d+3*s)
    {A : Type*} [AddCommGroup A] (P : ℕ → AddSubgroup A) (deg : A →+ ℤ)
    (start : ∃ x ∈ P 0, deg x = 1)
    (step : ∀ i < b+d+s, ∀ x ∈ P i, ∃ y ∈ P (i+1), deg y = 2*deg x)
    (terminal : Module.finrank k ((l.domRestrict D).range) + (b+d+s+1) ≤ N →
      ∀ x ∈ P (b+d+s), (3:ℤ) ∣ deg x) :
    Module.finrank k X ≤ N := by
  exact linear_upper hz hn hy
    (fun h => support_price P deg start step (terminal h))

end RootWindow
