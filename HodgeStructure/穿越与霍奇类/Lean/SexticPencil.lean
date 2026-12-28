import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Algebraic identities used for the weighted sextic pencil.
This file checks singular points of the displayed affine equation and the
boundary charts, not the comparison with hypergeometric motives. -/

set_option autoImplicit false
namespace SexticPencil

variable {K : Type} [Field K] [CharZero K]

def scale (K : Type) [Field K] : K := (81 / 2000 : K)^6 / 100
def F (t x y u : K) : K := u^2 - x^6/4 + x^5*y + y^5 + scale K*t
def Critical (t x y u : K) : Prop :=
  F t x y u = 0 ∧ -(3/2)*x^5+5*x^4*y = 0 ∧ x^5+5*y^4=0 ∧ 2*u=0

theorem complete_square (t x y z : K) :
    F t x y (z+x^3/2) = z^2+z*x^3+x^5*y+y^5+scale K*t := by
  unfold F
  ring

theorem scale_gamma : scale K * (50^50 * 6^6) = 25^25 * 30^30 := by
  norm_num [scale]

theorem critical_points (t x y u : K) :
    Critical t x y u ↔
      (t=0 ∧ x=0 ∧ y=0 ∧ u=0) ∨
      (t=1 ∧ x = -(81/2000) ∧ y = -(243/20000) ∧ u=0) := by
  constructor
  · rintro ⟨hf,hx,hy,hu⟩
    have hu0 := (mul_eq_zero.mp hu).resolve_left (by norm_num)
    subst u
    by_cases ax : x=0
    · left
      subst x
      have hy' : y^4 = 0 := by linear_combination hy / 5
      have ay : y = 0 := eq_zero_of_pow_eq_zero hy'
      subst y
      exact ⟨(mul_eq_zero.mp (show scale K*t=0 by simpa [F] using hf)).resolve_left
        (by norm_num [scale]),rfl,rfl,rfl⟩
    · right
      have h : x^4 * (y - (3/10)*x) = 0 := by linear_combination hx / 5
      have hy' := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 4 ax))
      rw [hy'] at hy
      have g : x^4 * (x + 81/2000) = 0 := by linear_combination hy
      have e : x = -(81/2000) := eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp g).resolve_left (pow_ne_zero 4 ax))
      have f : y = -(243/20000) := by rw [hy',e]; norm_num
      rw [e,f] at hf
      have l : scale K * (t-1) = 0 := by
        unfold F scale at hf
        unfold scale
        linear_combination hf
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left (by norm_num [scale])),
        e,f,rfl⟩
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num [Critical,F,scale]

theorem parameters (t : K) : (∃ x y u : K, Critical t x y u) ↔ t=0 ∨ t=1 := by
  simp only [critical_points]
  constructor
  · rintro ⟨_,_,_,h⟩
    exact h.imp And.left And.left
  · rintro (h|h)
    · exact ⟨0,0,0,.inl ⟨h,rfl,rfl,rfl⟩⟩
    · exact ⟨_,_,0,.inr ⟨h,rfl,rfl,rfl⟩⟩

theorem hessian (x y : K) (hx : x= -(81/2000)) (hy : y= -(243/20000)) :
    (-(15/2)*x^4+20*x^3*y)*(20*y^3)-(5*x^4)^2= -5*x^8 ∧
      -5*x^8 ≠ 0 := by
  rw [hx,hy]
  norm_num

theorem boundary (x y u : K) (hy : x^5=0) (hw : y^5=0) (hu : 2*u=0) :
    x=0 ∧ y=0 ∧ u=0 := by
  exact ⟨eq_zero_of_pow_eq_zero hy,eq_zero_of_pow_eq_zero hw,
    (mul_eq_zero.mp hu).resolve_left (by norm_num)⟩

theorem infinity_gradient (x y w z : K)
    (hx : 5*x^4*y=0) (hy : x^5+5*y^4*w=0)
    (hw : y^5+6*scale K*w^5=0) (hz : 2*z=0) :
    x=0 ∧ y=0 ∧ w=0 ∧ z=0 := by
  have h : x=0 ∨ y=0 := by
    rcases mul_eq_zero.mp hx with a|a
    · exact Or.inl (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp a).resolve_left (by norm_num)))
    · exact Or.inr a
  have ey : y=0 := by
    rcases h with ax|ay
    · rw [ax] at hy
      have w' : 5*y^4*w=0 := by simpa using hy
      rcases mul_eq_zero.mp w' with a|a
      · exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp a).resolve_left (by norm_num))
      · rw [a] at hw
        exact eq_zero_of_pow_eq_zero (show y^5=0 by simpa using hw)
    · exact ay
  subst y
  have a : x^5=0 := by simpa using hy
  have b : 6*scale K*w^5=0 := by simpa using hw
  exact ⟨eq_zero_of_pow_eq_zero a,rfl,
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp b).resolve_left (by norm_num [scale])),
    (mul_eq_zero.mp hz).resolve_left (by norm_num)⟩

theorem relation (a b c d e : ℤ) :
    a+b+c+d+e=0 ∧ 2*a+b=0 ∧ 3*b+5*c=0 ∧ c+5*d=0 ↔
    a=25*e ∧ b= -50*e ∧ c=30*e ∧ d= -6*e := by omega

end SexticPencil
