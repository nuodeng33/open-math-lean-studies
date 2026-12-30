import CrestSplit
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
open Polynomial Finset

namespace LocalArity
noncomputable section
variable {R : Type*} [CommRing R] {x y : R}

def pair (x y : R) := (Ideal.span {x} ⊔ Ideal.span {y} : Ideal R)

theorem first (x y : R) : x ∈ pair x y :=
  (le_sup_left : Ideal.span {x} ≤ pair x y) (Ideal.mem_span_singleton_self x)

theorem second (x y : R) : y ∈ pair x y :=
  (le_sup_right : Ideal.span {y} ≤ pair x y) (Ideal.mem_span_singleton_self y)

theorem step (n : ℕ) {z : R} (h : z ∈ pair x y ^ (n+1)) :
    ∃ b ∈ pair x y ^ n, ∃ c : R, z = x*b + y^(n+1)*c := by
  induction n generalizing z with
  | zero =>
    rw [pow_one,pair,Submodule.mem_sup] at h
    obtain ⟨a,ha,d,hd,rfl⟩ := h
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hd
    exact ⟨b,by simp,c,by rw [pow_one]⟩
  | succ n ih =>
    have he : pair x y ^ (n+1+1) =
        Ideal.span {x} * pair x y ^ (n+1) ⊔ Ideal.span {y} * pair x y ^ (n+1) := by
      rw [pow_succ' _ (n+1),← Ideal.sup_mul]
      rfl
    rw [he,Submodule.mem_sup] at h
    obtain ⟨a,ha,d,hd,rfl⟩ := h
    obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp ha
    obtain ⟨e,he,rfl⟩ := Ideal.mem_span_singleton_mul.mp hd
    obtain ⟨b',hb',c,rfl⟩ := ih he
    have ht : y * b' ∈ pair x y ^ (n+1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (second x y) hb'
    exact ⟨b+y*b',(pair x y ^ (n+1)).add_mem hb ht,c,by ring⟩

variable [IsDomain R]

theorem peel (hx : Prime x) (hy : ¬ x ∣ y) (n : ℕ) {a b : R}
    (h : x*a + y^n*b ∈ pair x y ^ (n+1)) :
    a ∈ pair x y ^ n ∧ b ∈ pair x y := by
  obtain ⟨c,hc,d,he⟩ := step n h
  have hs : y^n*(b-y*d) = x*(c-a) := by
    rw [pow_succ] at he
    linear_combination he
  have hh := (hx.dvd_or_dvd (show x ∣ y^n*(b-y*d) from ⟨_,hs⟩)).resolve_left
    (fun e => hy (hx.dvd_of_dvd_pow e))
  obtain ⟨t,ht⟩ := hh
  rw [ht,mul_left_comm] at hs
  have hz := mul_left_cancel₀ hx.ne_zero hs
  constructor
  · rw [show a = c - y^n*t by rw [hz]; ring]
    exact (pair x y ^ n).sub_mem hc (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (second x y) _))
  · rw [sub_eq_iff_eq_add.mp ht]
    exact (pair x y).add_mem (Ideal.mul_mem_right _ _ (first _ _))
      (Ideal.mul_mem_right _ _ (second _ _))

end
end LocalArity
