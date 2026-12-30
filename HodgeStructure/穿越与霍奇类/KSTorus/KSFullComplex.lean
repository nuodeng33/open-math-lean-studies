import KSFullAdditive
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

namespace KSTorus
open KSClifford Finset
open scoped Matrix ComplexConjugate
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

structure Mark (N : Type*) [Fintype N] [DecidableEq N] where
  J : Mat ℝ N
  complex : J*J = -1

namespace Mark
variable (P : Mark N)

def tangent : Mat ℝ N := P.Jᵀ

theorem tangentSquare : P.tangent * P.tangent = -1 := by
  rw [tangent,←Matrix.transpose_mul,P.complex,Matrix.transpose_neg,Matrix.transpose_one]

theorem tangentTwice (x : N → ℝ) : P.tangent *ᵥ P.tangent *ᵥ x = -x := by
  rw [Matrix.mulVec_mulVec,P.tangentSquare,Matrix.neg_mulVec,Matrix.one_mulVec]

def act (z : ℂ) (x : N → ℝ) := z.re • x + z.im • (P.tangent *ᵥ x)

def embed (x : N → ℝ) : N → ℂ := fun i => ⟨x i,-(P.tangent *ᵥ x) i⟩

def project (x : N → ℂ) := fun i => (x i).re

theorem projectEmbed (x : N → ℝ) : project (P.embed x) = x := rfl

theorem embedAdd (x y : N → ℝ) : P.embed (x+y) = P.embed x + P.embed y := by
  funext i
  apply Complex.ext <;> simp [embed,Matrix.mulVec_add,add_comm]

theorem embedAct (x : N → ℝ) (z : ℂ) : P.embed (P.act z x) = z • P.embed x := by
  have u : P.tangent *ᵥ (P.act z x) = z.re • (P.tangent *ᵥ x) + z.im • (-x) := by
    rw [act,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,P.tangentTwice]
  funext i
  apply Complex.ext
  · simp [embed,act,Complex.mul_re]
  · simp [embed,u,Complex.mul_im]
    ring

def model : Submodule ℂ (N → ℂ) where
  carrier := Set.range P.embed
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,P.embedAdd x y⟩
  zero_mem' := by
    refine ⟨0,?_⟩
    funext i
    apply Complex.ext <;> simp [embed]
  smul_mem' := by
    rintro z _ ⟨x,rfl⟩
    exact ⟨_,P.embedAct _ _⟩

abbrev Space := ↥P.model

def home : (N → ℝ) ≃ₜ P.Space where
  toFun x := ⟨P.embed x,x,rfl⟩
  invFun z := project z.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨z,x,rfl⟩
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    simp only [embed,Matrix.mulVec,dotProduct,Complex.mk_eq_add_mul_I]
    fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtypeVal)

theorem homeAdd (x y : N → ℝ) : P.home (x+y) = P.home x + P.home y :=
  Subtype.ext (P.embedAdd _ _)

theorem homeAct (x : N → ℝ) (z : ℂ) : P.home (P.act z x) = z • P.home x :=
  Subtype.ext (P.embedAct _ _)

theorem inverseAddition (x y : P.Space) :
    P.home.symm (x+y) = P.home.symm x + P.home.symm y := by
  apply P.home.injective
  rw [P.homeAdd,P.home.apply_symm_apply,P.home.apply_symm_apply,P.home.apply_symm_apply]

theorem inverseScale (x : P.Space) (z : ℂ) :
    P.home.symm (z • x) = P.act z (P.home.symm x) := by
  apply P.home.injective
  rw [P.homeAct,P.home.apply_symm_apply,P.home.apply_symm_apply]

end Mark
end
end KSTorus
