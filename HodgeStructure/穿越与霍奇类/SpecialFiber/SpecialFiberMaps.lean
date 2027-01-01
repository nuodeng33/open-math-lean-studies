import SpecialFiberBasic

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {R : Type*} [Ring R]

variable (c : Extension R A)

noncomputable def act (x : R) : Module.End K (V ⧸ A) :=
  A.mapQ A (c.rep x) (c.stable x)

theorem on_mk (x : R) (z : V) :
    act c x (A.mkQ z) = A.mkQ (c.rep x z) := rfl

theorem equal_read {t u : Module.End K V} (h : Small A (t-u)) (z : V) :
    A.mkQ (t z) = A.mkQ (u z) :=
  (Submodule.Quotient.eq A).mpr (h z)

theorem mk_ext {t u : Module.End K (V ⧸ A)}
    (h : ∀ z, t (A.mkQ z) = u (A.mkQ z)) : t = u := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective A v
  rw [← hz]
  exact h z

theorem act_one : act c 1 = 1 := by
  apply mk_ext
  intro z
  rw [on_mk]
  exact equal_read c.unit z

end SpecialFiber
