import TwinDegree

open Polynomial
namespace TwinShift
variable {R : Type*} [CommRing R]
variable {f h j : R[X]} {n m k l : ℕ}

def Pair (m k l : ℕ) (P Q : Matrix (Fin 2) (Fin 2) R[X]) : Prop :=
  (P*Q = (1-X^m:R[X]) • (1:Matrix (Fin 2) (Fin 2) R[X]) ∧
   Q*P = (1-X^m:R[X]) • (1:Matrix (Fin 2) (Fin 2) R[X])) ∧
  (∀ i t, (P i t).coeff 0 = (1:Matrix (Fin 2) (Fin 2) R) i t ∧
          (Q i t).coeff 0 = (1:Matrix (Fin 2) (Fin 2) R) i t) ∧
  Bounds P k ∧ Bounds Q l ∧ signal P ≠ 0 ∧ signal Q = -signal P

theorem witness [Nontrivial R] (hf : h*j*f=1-X^m) (hm : 1<m) (hn : 0<n)
    (hf₀ : f.coeff 0=1) (hh₀ : h.coeff 0=1) (hj₀ : j.coeff 0=1)
    (hdf : f.natDegree ≤ 2*n+1) (hdh : h.natDegree+n < k) (hdj : j.natDegree+n < l)
    (hneq : h.coeff 1 ≠ j.coeff 1) :
    Pair m k l (front n f h) (back n f j) := by
  refine ⟨paired hf n, flat hn hf₀ hh₀ hj₀, degree_front hdf hdh, degree_back hdf hdj, ?_⟩
  obtain ⟨hp,hq⟩ := signals hn hf₀ hh₀ hj₀
  have rel := elementary hf hm hf₀ hh₀ hj₀
  have eq := eq_neg_of_add_eq_zero_left (by
    rw [← add_assoc]
    exact rel : f.coeff 1 + (h.coeff 1 + j.coeff 1)=0)
  rw [hp,hq,eq]
  constructor
  · rw [show -(h.coeff 1+j.coeff 1)+2*h.coeff 1 = h.coeff 1 - j.coeff 1 by ring]
    exact sub_ne_zero.mpr hneq
  · ring

theorem midpoint [Nontrivial R] (hk : 3≤k) (hm : m=2*k-1)
    (hf : h*j*f=1-X^m)
    (hf₀ : f.coeff 0=1) (hh₀ : h.coeff 0=1) (hj₀ : j.coeff 0=1)
    (hdf : f.natDegree ≤ 2*k-3) (hdh : h.natDegree ≤ 1) (hdj : j.natDegree ≤ 1)
    (hneq : h.coeff 1 ≠ j.coeff 1) :
    Pair m k k (front (k-2) f h) (back (k-2) f j) :=
  witness hf (by omega) (by omega) hf₀ hh₀ hj₀ (by omega) (by omega) (by omega) hneq

theorem off_center [Nontrivial R] (hk : 2≤k) (hm : 2*k≤m) (hl : k+l=m+1)
    (hf : j*f=1-X^m)
    (hf₀ : f.coeff 0=1) (hj₀ : j.coeff 0=1)
    (hdf : f.natDegree ≤ 2*k-1) (hdj : j.natDegree ≤ m-(2*k-1))
    (hneq : f.coeff 1 ≠ 0) :
    Pair m k l (front (k-1) f 1) (back (k-1) f j) := by
  have h : (1:R[X])*j*f=1-X^m := by rw [one_mul,hf]
  refine witness h (by omega) (by omega) hf₀ (by simp) hj₀ (by omega) ?_ (by omega) ?_
  · rw [natDegree_one]
    omega
  · have e := elementary h (by omega) hf₀ (by simp) hj₀
    intro eq
    rw [←eq,coeff_one] at e
    exact hneq (by simpa using e)

end TwinShift
