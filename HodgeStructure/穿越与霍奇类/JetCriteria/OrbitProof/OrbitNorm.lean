import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel

namespace OrbitNorm
variable {M E T : Type*} [AddCommGroup M] [AddCommGroup E] [AddCommGroup T]

theorem sumBase (i : E →+ M) (l : M →+ E)
    (triple : ∀ t, l (i t)=t+t+t)
    (x : M) (e f g b : E) (h : e+f+g=b-l x) :
    l (x+i e)+l (x+i f)+l (x+i g)=b+b+b := by
  have hb : b = e+f+g+l x := by rw [h,sub_add_cancel]
  simp only [map_add,triple]
  rw [hb]; abel

theorem onKernel (p : T →+ E)
    (two : ∀ x, p x=0 → x+x=0)
    {x y : T} (same : p x=p y) : (x+x+x)-(y+y+y)=x-y := by
  have h := two (x-y) (by rw [map_sub,same,sub_self])
  calc
    _ = (x-y)+(x-y)+(x-y) := by abel
    _ = x-y := by rw [h,zero_add]

theorem matching (p : T →+ E)
    (two : ∀ x, p x=0 → x+x=0)
    (l h v : T) (hv : p v=p l+(p h+p h+p h)) :
    ∃! z : T, p z=p h ∧ l+(z+z+z)=v := by
  let z := h+(v-(l+(h+h+h)))
  have e : p z=p h := by
    unfold z
    simp only [map_add,map_sub,hv,sub_self,add_zero]
  have ez : l+(z+z+z)=v := by
    have hh := onKernel p two e
    calc
      _ = l+((z+z+z)-(h+h+h))+(h+h+h) := by abel
      _ = l+(z-h)+(h+h+h) := by rw [hh]
      _ = v := by unfold z; abel
  refine ⟨z,⟨e,ez⟩,?_⟩
  intro a ha
  have r := onKernel p two (ha.1.trans e.symm)
  rw [add_left_cancel (ha.2.trans ez.symm),sub_self] at r
  exact sub_eq_zero.mp r.symm

end OrbitNorm