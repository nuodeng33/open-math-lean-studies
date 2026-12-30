import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

namespace RelativeSp
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {β : LinearMap.BilinForm K V} {A B : Module.End K V} {x y z : V}
variable {L : Submodule K (Module.End K V)}

def skew (β : LinearMap.BilinForm K V) := ∀ x y, β x y = -β y x
def tangent (β : LinearMap.BilinForm K V) (A : Module.End K V) :=
  ∀ x y, β (A x) y = -β x (A y)
def bracketClosed (L : Submodule K (Module.End K V)) :=
  ∀ A ∈ L, ∀ B ∈ L, A * B - B * A ∈ L
def S (β : LinearMap.BilinForm K V) (x y : V) : Module.End K V :=
  (β x).smulRight y + (β y).smulRight x

theorem applyS (β : LinearMap.BilinForm K V) (x y z : V) :
    S β x y z = β x z • y + β y z • x := rfl

theorem flipS (β : LinearMap.BilinForm K V) (x y : V) :
    S β x y = S β y x := add_comm _ _

theorem sumS (β : LinearMap.BilinForm K V) (x y z : V) :
    S β (x+y) z = S β x z + S β y z := by
  ext
  simp only [applyS,map_add,LinearMap.add_apply,add_smul,smul_add]
  abel

theorem scaleS (β : LinearMap.BilinForm K V) (a : K) (x y : V) :
    S β (a • x) y = a • S β x y := by
  ext
  simp only [applyS,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_add,smul_smul,mul_comm]

theorem zeroS (β : LinearMap.BilinForm K V) (x : V) : S β 0 x = 0 := by
  simpa only [zero_smul] using scaleS β 0 x x

theorem symplectic (h : skew β) (x y : V) : tangent β (S β x y) := by
  intro u v
  simp only [applyS,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [h u x,h u y]
  ring

theorem bracket (h : tangent β A) (x y : V) :
    A * S β x y - S β x y * A = S β (A x) y + S β (A y) x := by
  ext z
  simp only [mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.add_apply,applyS,
    map_add,map_smul,h x z,h y z,neg_smul]
  abel

theorem action (hl : bracketClosed L) (ha : A ∈ L) (h : tangent β A)
    (hs : S β x y ∈ L) : S β (A x) y + S β (A y) x ∈ L := by
  rw [←bracket h]
  exact hl _ ha _ hs

end
end RelativeSp
