import ContactTrace
import Mathlib.Algebra.Ring.GeomSum

namespace TwinContact
variable {R : Type*} [CommRing R] {q : ℕ} {t : R}

theorem presentation (x h : R) (ht : t*t=0) (hq : 2≤q) :
    let Y := branch x h t q
    let U := arrow x h t q
    Y^2=(h*x^(2*q)) • (1:Big R (2*q-1)) ∧ Y*U=U*Y ∧ U^(2*q)=0 ∧
      bigTrace U=0 ∧ bigTrace (Y*U)=2*x*h*t :=
  ⟨branch_square x h ht hq,commute x h ht hq,dies x h ht q,trace_arrow x h t q,
    trace_main x h ht hq⟩

theorem residues [IsDomain R] [CharZero R] (hq : 1≤q) {x w a b : R}
    (hx : x≠0) (hw : w≠0) (h₀ : a+b=0)
    (h₁ : x^q*w*(a-b)=2*x*w^2) :
    x^(q-1)*a=w ∧ x^(q-1)*b= -w := by
  have h₂ : b= -a := eq_neg_of_add_eq_zero_right h₀
  have h₃ : x^(q-1)*a=w := by
    apply mul_left_cancel₀ (show 2*x*w≠0 from
      mul_ne_zero (mul_ne_zero (by norm_num) hx) hw)
    rw [h₂,← Nat.sub_add_cancel hq, pow_succ] at h₁
    convert h₁ using 1 <;> ring
  rw [h₂,mul_neg,h₃]
  exact ⟨rfl,rfl⟩

theorem repair (B z w h : R) (hw : w^2=h) (q : ℕ) :
    (-h * (∑ l ∈ Finset.range (2*q), B^l))*(B-1)*z^2 +
    (B^q*w*z)^2 - h*z^2=0 := by
  rw [mul_assoc (-h),geom_sum_mul,mul_pow,mul_pow,hw,←pow_mul,Nat.mul_comm q 2]
  ring

theorem stationary (v h z u B : R) (hb : B^2=v^2*h) :
    -h*(1+v^2*h+v^4*h^2)*(B-1)*(B+1)*z^2 -
      (2*v^3*h^2*z+u)*u+(u+v^3*h^2*z)^2-h*z^2=0 := by
  rw [mul_assoc (-h*_) (B-1),show (B-1)*(B+1)=B^2-1 by ring,hb]
  ring

end TwinContact
