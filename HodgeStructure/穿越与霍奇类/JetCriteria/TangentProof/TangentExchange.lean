import Mathlib.Algebra.Module.LinearMap.Basic

namespace TangentExchange

variable {M : Type*} [AddCommGroup M] (u v : M →+ M) (x : M)

theorem exchange (hx : u x = x) (hc : u (v x) = -v (u x)) :
    u (v x) = -v x := by
  rw [hc,hx]

theorem forward (hv : v (v x) = x) : v (x+v x)=x+v x := by
  rw [map_add,hv,add_comm]

theorem backwards (hx : u x=x) (hc : u (v x) = -v (u x)) :
    x + v x + u (x + v x) = x+x := by
  rw [map_add,hx,exchange u v x hx hc,add_add_add_comm,add_neg_cancel,add_zero]

theorem retains (hx : u x=x) (hv : v (v x)=x)
    (hc : u (v x) = -v (u x)) (nx : x+x≠0) :
    x + v x ≠ 0 ∧ v (x + v x) = x + v x ∧ x + v x + u (x + v x) = x+x := by
  have h := backwards u v x hx hc
  refine ⟨?_,forward v x hv,h⟩
  intro h0
  rw [h0,map_zero,add_zero] at h
  exact nx h.symm

end TangentExchange