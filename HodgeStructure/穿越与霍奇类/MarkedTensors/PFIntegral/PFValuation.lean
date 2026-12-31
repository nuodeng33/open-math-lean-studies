import PFHeight
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.RingTheory.Coprime.Basic

namespace PFInt

theorem unitPower {u p : ℤ} (h : IsCoprime u p) (s : ℕ) :
    IsCoprime u (p^s) := by
  obtain ⟨a,b,hab⟩ := h
  induction s with
  | zero =>
    exact ⟨0,1,by simp⟩
  | succ s h =>
    obtain ⟨c,d,hcd⟩ := h
    refine ⟨a*c*u+a*d*p^s+b*c*p,b*d,?_⟩
    calc
      _ = (a*u+b*p)*(c*u+d*p^s) := by ring
      _ = _ := by rw [hab,hcd,one_mul]

theorem integerHeight {p u : ℤ} (hp : 1<p) (hu : IsCoprime u p)
    (j k s : ℕ) (hs : 0<s) :
    (Int.gcd (p^k*u) (p^(j+s)) : ℤ) ∣ p^j ↔ k ≤ j := by
  rw [←solveCongruence]
  constructor
  · rintro ⟨a,b,hab⟩
    by_contra hh
    have e : p^(j+1) ∣ p^j := by
      rw [hab]
      apply dvd_add
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) u) a
      · exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) b
    have hl := Int.le_of_dvd (Int.pow_pos (by omega)) e
    exact (not_lt_of_ge hl) (pow_lt_pow_right₀ hp (by omega))
  · intro hj
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨a,b,hab⟩ := unitPower hu s
    refine ⟨p^d*a,b,?_⟩
    calc
      _ = p^j*(a*u+b*p^s) := by rw [hab,mul_one]
      _ = _ := by rw [hd];ring

theorem residualHeight {p u q : ℤ} (hp : 1<p) (hu : IsCoprime u p)
    (j k s : ℕ) (hs : 0<s) (hq : 2*q=p^k*u) :
    lies q (p^(j+s)) (times (p^j) (residualInts q)) ↔ k ≤ j := by
  rw [exactResidual,real_exact,hq]
  exact integerHeight hp hu j k s hs

theorem pairHeight {p u g : ℤ} (hp : 1<p) (hu : IsCoprime u p)
    (j k s : ℕ) (hs : 0<s) (hg : g=p^k*u) :
    pairRealizes g (p^j) (p^(j+s)) ↔ k ≤ j := by
  rw [pair_exact,hg]
  exact integerHeight hp hu j k s hs

theorem blockedForever {p : ℤ} (hp : 1<p) (j s : ℕ) (hs : 0<s) :
    ¬(Int.gcd 0 (p^(j+s)) : ℤ) ∣ p^j := by
  rw [←solveCongruence]
  rintro ⟨a,b,hab⟩
  have h : p^(j+s) ∣ p^j := ⟨b,by simpa using hab⟩
  have hl := Int.le_of_dvd (Int.pow_pos (by omega)) h
  exact (not_lt_of_ge hl) (pow_lt_pow_right₀ hp (by omega))

end PFInt
