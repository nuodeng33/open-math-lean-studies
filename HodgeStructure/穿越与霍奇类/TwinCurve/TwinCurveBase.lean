import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TwinCurve

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def doubleMap (A : Module.End K V) : Module.End K (V × V) :=
  LinearMap.prodMap A A

def cubic (A : Module.End K V) := A^3 + A

def lift (A : Module.End K V) : Module.End K (V × V) :=
  ((cubic A).comp (LinearMap.snd K V V)).prod (LinearMap.fst K V V)

theorem double_eq (A : Module.End K V) (p : V × V) :
    doubleMap A p = (A p.1, A p.2) := rfl

theorem lift_eq (A : Module.End K V) (p : V × V) :
    lift A p = (cubic A p.2,p.1) := rfl

theorem cube_eq (A : Module.End K V) (x : V) :
    cubic A x = A (A (A x)) + A x := by
  rw [cubic,pow_succ,pow_two,LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp]

end TwinCurve
