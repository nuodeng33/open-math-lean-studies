import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

noncomputable section

namespace IsotropicSpin

open Module

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

def DualPair (A D : E →ₗ[K] E) : Prop :=
  ∀ x, A (D x) + D (A x) = x

def Oppose (A B : E →ₗ[K] E) : Prop :=
  ∀ x, A (B x) + B (A x) = 0

theorem sides {A D : E →ₗ[K] E} (hz : ∀ x, A (A x)=0)
    (h : DualPair A D) : A.range = A.ker := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact hz y
  · intro hx
    have hu := h x
    rw [LinearMap.mem_ker.mp hx,map_zero,add_zero] at hu
    exact ⟨D x,hu⟩

theorem half [FiniteDimensional K E] {A D : E →ₗ[K] E}
    (hz : ∀ x, A (A x)=0) (h : DualPair A D) :
    2*finrank K A.ker = finrank K E := by
  have hh := A.finrank_range_add_finrank_ker
  rw [sides hz h] at hh
  omega

def onNull (A B : E →ₗ[K] E) (h : Oppose A B) : A.ker →ₗ[K] A.ker :=
  B.restrict (by
    intro x hx
    have hu := h x
    rw [LinearMap.mem_ker.mp hx,map_zero,add_zero] at hu
    exact hu)

def link (A B : E →ₗ[K] E) (h : Oppose A B) :
    (onNull A B h).ker ≃ₗ[K] (A.ker ⊓ B.ker : Submodule K E) where
  toFun x := ⟨x.val.val,x.val.property,congrArg Subtype.val (LinearMap.mem_ker.mp x.property)⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,LinearMap.mem_ker.mpr
    (Subtype.ext (LinearMap.mem_ker.mp x.property.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quarter [FiniteDimensional K E] {A B D C : E →ₗ[K] E}
    (ha : ∀ x, A (A x)=0) (hb : ∀ x, B (B x)=0)
    (hd : DualPair A D) (hc : DualPair B C)
    (hu : Oppose A B) (hv : Oppose A C) :
    4 * finrank K (A.ker ⊓ B.ker : Submodule K E) = finrank K E := by
  have h₁ := half ha hd
  have h₂ : ∀ x, onNull A B hu (onNull A B hu x) = 0 :=
    fun x => Subtype.ext (hb x.val)
  have h₃ : DualPair (onNull A B hu) (onNull A C hv) :=
    fun x => Subtype.ext (hc x.val)
  have h₄ := half h₂ h₃
  rw [(link A B hu).finrank_eq] at h₄
  omega

theorem transverse {A B : E →ₗ[K] E} {x : E} {z : K}
    (hn : z ≠ 0) (hp : ∀ y, A (B y)+B (A y)=z • y)
    (ha : A x=0) (hb : B x=0) : x=0 := by
  have h := hp x
  rw [ha,hb,map_zero,map_zero,add_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hn

end IsotropicSpin
