import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Int.Basic

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

structure Frame (𝕜 E T : Type*) [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup T] [Module 𝕜 T] where
  pair : E →ₗ[𝕜] Module.Dual 𝕜 E
  onto : Function.Surjective pair
  carrier : Submodule 𝕜 E
  proj : E →ₗ[𝕜] T
  covers : ∀ t : T, ∃ x ∈ carrier, proj x = t
  small : ∀ x, pair x ∈ carrier.dualAnnihilator → x ∈ carrier ∧ proj x = 0
  form : T →ₗ[𝕜] Module.Dual 𝕜 T
  on_carrier : ∀ x ∈ carrier, ∀ y ∈ carrier, pair x y = form (proj x) (proj y)
  level : ℤ → Submodule 𝕜 E
  separated : ∀ i x, pair x ∈ (level (-i)).dualAnnihilator → x ∈ level (i+1)

theorem split_form {r f : Submodule 𝕜 E} (a : Module.Dual 𝕜 E)
    (h : ∀ y ∈ r ⊓ f, a y = 0) :
    ∃ b ∈ r.dualAnnihilator, ∃ c ∈ f.dualAnnihilator, b+c = a := by
  have ha : a ∈ (r ⊓ f).dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr h
  rw [Subspace.dualAnnihilator_inf_eq] at ha
  exact Submodule.mem_sup.mp ha

end FilteredForm
