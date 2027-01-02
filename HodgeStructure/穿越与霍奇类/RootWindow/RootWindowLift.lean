import RootWindowCard

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

def Solutions (l : U →ₗ[k] B) (r : U →ₗ[k] C) (c : C) :=
  { z : U // l z = 0 ∧ r z = c }

noncomputable def translate {c : C} (z : Solutions l r c) :
    LinearMap.ker (r.domRestrict (LinearMap.ker l)) ≃ Solutions l r c where
  toFun v :=
    ⟨v.val.val + z.val, by
      have a : l v.val.val = 0 := v.val.property
      have b : r v.val.val = 0 := v.property
      simp only [map_add, a, b, z.property.1, z.property.2,zero_add,and_self]⟩
  invFun y :=
    ⟨⟨y.val-z.val, by
        rw [LinearMap.mem_ker, map_sub,y.property.1,z.property.1,sub_self]⟩,
      by
        change r (y.val-z.val) = 0
        rw [map_sub,y.property.2,z.property.2,sub_self]⟩
  left_inv v := Subtype.ext (Subtype.ext (add_sub_cancel_right _ _))
  right_inv y := Subtype.ext (sub_add_cancel _ _)

end RootWindow
