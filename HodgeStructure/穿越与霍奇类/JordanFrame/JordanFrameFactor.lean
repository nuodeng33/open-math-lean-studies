import JordanFrameBound
import Mathlib.Algebra.Ring.GeomSum

namespace JordanFrame

variable {R : Type*} [CommRing R] {w t z : R} {s m r r' d a : ℕ}

theorem partial_nonzero (h : z^s ≠ 1) : (∑ i ∈ Finset.range s, z^i) ≠ 0 := by
  intro hh
  have e := geom_sum_mul z s
  rw [hh,zero_mul] at e
  exact h (sub_eq_zero.mp e.symm)

theorem trace_nonzero [IsDomain R] [CharZero R] (h : z^s ≠ 1) (hd : 0<d) :
    (d:R)*(∑ i ∈ Finset.range s, z^i) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (partial_nonzero h)

theorem root_segment (x z : R) (ht : t*t=0) (s : ℕ) :
    ∏ i ∈ Finset.range (s+1), (x-z^i*t) =
      x^(s+1)-(∑ i ∈ Finset.range (s+1), z^i)*t*x^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ,ih,Finset.sum_range_succ _ (s+1)]
    have h : t^2=0 := by rw [sq,ht]
    have e : (∑ i ∈ Finset.range (s+1), z^i)*x^s*z^(s+1)*t^2=0 := by rw [h,mul_zero]
    rw [← add_zero (x^(s+1+1)-_),← e]
    ring

theorem padded {f g : R} (h : f*g=(w^(d+1))^m-t^m) (ht : t^m=0)
    (hdeg : r+r'+(d+1)*m = d*a) (hf : w^r*f=0) : (w^d)^a=0 := by
  rw [ht,sub_zero,← pow_mul] at h
  have z : (w^r*f)*(w^r'*g) = w^(r+r')*(f*g) := by rw [pow_add]; ring
  rw [hf,zero_mul,h,← pow_add,hdeg] at z
  rw [← pow_mul,z.symm]

end JordanFrame
