import RootWindowImprove

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

theorem sum_surject (h : Jet l r j w q) (hw : Function.Surjective w) :
    Function.Surjective l := by
  intro b
  obtain ⟨c,hc⟩ := hw (-j b)
  obtain ⟨z,hz⟩ := h.roots c
  have hj : j (b-l z) = 0 := by rw [map_sub, h.relation, hz, hc, neg_neg, sub_self]
  obtain ⟨t,ht⟩ := h.generate _ hj
  exact ⟨q t + z, by rw [map_add, ht,sub_add_cancel]⟩

theorem full_count [FiniteDimensional k U] [FiniteDimensional k B]
    [FiniteDimensional k C] [FiniteDimensional k T]
    (h : Jet l r j w q) (hw : Function.Surjective w)
    (hu : Module.finrank k U = Module.finrank k B + Module.finrank k C) :
    Module.finrank k (LinearMap.ker l) = Module.finrank k C ∧
    Module.finrank k (LinearMap.ker (r.domRestrict (LinearMap.ker l))) = Module.finrank k T := by
  have hl := sum_surject h hw
  refine ⟨?_,residual_dim h hl hw hu⟩
  have h' := surjective_dim hl
  omega

end RootWindow
