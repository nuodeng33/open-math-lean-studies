import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.Basic

/-! Division-free factorization for the compactly supported cyclic-cover construction. -/
namespace MassNorm
open Finset
variable {A : Type*} [CommRing A]

theorem expansion (u : A) (n : ℕ) :
    ∑ j ∈ range n, (u + 1) ^ j =
      ∑ k ∈ range n, (n.choose (k+1) : A) * u ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    have e : ∑ k ∈ range (n+1), (n.choose (k+1) : A) * u ^ k =
        ∑ k ∈ range n, (n.choose (k+1) : A) * u ^ k := by
      rw [sum_range_succ, Nat.choose_succ_self]
      simp
    rw [← e, add_pow]
    simp only [one_pow,mul_one,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,mul_comm (u ^ k),add_comm]

theorem divides {N q k : ℕ} (h : N.Coprime q.factorial) (hk : k < q) :
    N ∣ N.choose (k+1) := by
  cases N with
  | zero => simp
  | succ n =>
    apply (h.coprime_dvd_right (Nat.dvd_factorial (Nat.succ_pos k) hk)).dvd_of_dvd_mul_right
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_right _ _

theorem factor {N q : ℕ} (h : N.Coprime q.factorial) (hN : (N : A) = 0)
    (g : A) : (g-1)^q ∣ ∑ j ∈ range N, g^j := by
  have e := expansion (g-1) N
  rw [sub_add_cancel] at e
  rw [e]
  refine dvd_sum fun k _ => ?_
  by_cases hk : k < q
  · obtain ⟨c, hc⟩ := divides h hk
    rw [hc,Nat.cast_mul,hN,zero_mul,zero_mul]
    exact dvd_zero _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (not_lt.mp hk)) _

theorem fundamental {N q : ℕ} (h : N.Coprime q.factorial)
    (hN : (N : A) = 0) (g : A) (hg : g^N=1) :
    ∃ Q : A, (g-1)^q * Q = ∑ j ∈ range N, g^j ∧
      (g-1)^q * Q * (g-1) = 0 := by
  obtain ⟨Q,e⟩ := factor h hN g
  refine ⟨Q,e.symm,?_⟩
  rw [← e,geom_sum_mul,hg,sub_self]

end MassNorm
