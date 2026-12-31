import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace KSWeb
variable {K : Type} [Field K]

def det (u v : K × K) : K := u.1*v.2-u.2*v.1
def scale (x : K) (v : K × K) : K × K := (x*v.1,x*v.2)
def shift (h : K) (u v : K × K) : K × K := (u.1+h*v.1,u.2+h*v.2)
def tr (u v : K × K) : K := u.2-v.1

theorem det_scale (x : K) (u v : K × K) : det u (scale x v) = x*det u v := by
  simp only [det,scale]; ring

theorem det_swap (u v : K × K) : det u v = -det v u := by
  simp only [det]; ring

theorem at_pole {F b : K} {a v : K × K} (h : F*det a v=1) :
    F*det v (scale b a) = -b := by
  rw [det_scale,det_swap]
  calc
    _ = -b*(F*det a v) := by ring
    _ = _ := by rw [h,mul_one]

structure Jet (K : Type) [Field K] where
  F : K
  A : K
  t : K
  r : K
  u : K × K
  β : K × K
  a0 : A ≠ 0
  t0 : t ≠ 0
  r0 : r ≠ 0
  bt : β.2 ≠ 0
  eq : F * det u β = A^2

namespace Jet
variable (J : Jet K)

def normal (h : K) := shift h J.u J.β
def tangent := scale J.r J.β
def jac (h : K) := det (J.normal h) J.tangent
def residue := J.r / J.t^2
def coeff (τ : K) := J.A*J.t/τ

theorem Jinv (h : K) : J.jac h=det J.u J.tangent := by
  simp only [jac,normal,tangent,det,scale,shift]; ring

theorem Jform (h : K) : J.F*J.jac h=J.A^2*J.r := by
  rw [J.Jinv,tangent,det_scale,mul_left_comm,J.eq,mul_comm]

theorem Jnz (h : K) : J.jac h ≠ 0 := by
  intro hz
  have h₀ := J.Jform h
  rw [hz,mul_zero] at h₀
  exact mul_ne_zero (pow_ne_zero 2 J.a0) J.r0 h₀.symm

theorem trace_shift (h : K) :
    tr (J.normal h) J.tangent = tr J.u J.tangent + h*J.β.2 := by
  simp only [tr,normal,shift]; ring

theorem choose (z : K) :
    ∃! h : K, tr (J.normal h) J.tangent=z := by
  let h := (z-tr J.u J.tangent)/J.β.2
  have hm : h*J.β.2=z-tr J.u J.tangent := div_mul_cancel₀ _ J.bt
  refine ⟨h,by dsimp only; rw [J.trace_shift,hm]; ring,?_⟩
  intro w hw
  rw [J.trace_shift] at hw
  apply mul_right_cancel₀ J.bt
  rw [hm,← hw]
  ring

theorem steer (τ : K) (ht : τ^2=J.jac 0) :
    ∃! h : K, tr (J.normal h) J.tangent=2*τ ∧
        tr (J.normal h) J.tangent ^ 2=4*J.jac h := by
  obtain ⟨h,hh,hu⟩ := J.choose (2*τ)
  refine ⟨h,⟨hh,?_⟩,fun w hw => hu w hw.1⟩
  rw [hh,J.Jinv,← J.Jinv 0,← ht]
  ring

theorem root_nz {τ : K} (ht : τ^2=J.jac 0) : τ ≠ 0 := by
  intro h
  apply J.Jnz 0
  rw [← ht,h]
  simp

theorem scale_sign (τ : K) : J.coeff (-τ) = -J.coeff τ := by
  rw [coeff,coeff,div_neg]

theorem norm (τ : K) (ht : τ^2=J.jac 0) (x y : K) :
    J.residue * (J.coeff τ*x) * (J.coeff τ*y) = J.F*x*y := by
  have ht₀ := J.root_nz ht
  have ht₁ := J.t0
  have h := J.Jform 0
  rw [← ht] at h
  simp only [residue,coeff]
  field_simp
  linear_combination -x*y*h

theorem unitVec (τ : K) (ht : τ^2=J.jac 0) (w : K) (hw : w^2=J.F) (hw₀ : w ≠ 0) :
    J.residue * (J.coeff τ*w⁻¹) * (J.coeff τ*w⁻¹) = 1 := by
  rw [J.norm τ ht,← hw,sq,mul_assoc w w (w⁻¹),mul_inv_cancel₀ hw₀,mul_one,mul_inv_cancel₀ hw₀]

end Jet
end KSWeb
