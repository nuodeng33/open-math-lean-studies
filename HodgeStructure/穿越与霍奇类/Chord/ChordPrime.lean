import ChordCost
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace CycleRead
open Polynomial Finset
noncomputable section

variable {m h d : ℕ}

theorem primes (hm : 1 < m) (ho : Odd m) (d n : ℕ) :
    ∃ h : ℕ, Odd h ∧ m^d ∣ h ∧ n < h ∧ (2*h+1).Prime := by
  let r := m^d
  have hr : 0 < r := pow_pos (lt_trans Nat.zero_lt_one hm) d
  have h2 : (2*r+1).Coprime 2 := Nat.coprime_two_right.mpr (odd_two_mul_add_one r)
  have hc : (2*r+1).Coprime (2*r) := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hn : 2 * (2*r) ≠ 0 := by omega
  obtain ⟨p,hp,hpr,hq⟩ := Nat.forall_exists_prime_gt_and_modEq
    (2*n+2*r+1) hn (h2.mul_right hc)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (show 2*r+1 ≤ p by omega)).mp hq.symm
  have e : 2 * (r*(2*t+1))+1 = p := by
    have a : p = 2*r+1+2*(2*r)*t := by omega
    rw [a]
    ring
  exact ⟨r*(2*t+1), ho.pow.mul (odd_two_mul_add_one t),dvd_mul_right _ _,by omega,
    e.symm ▸ hpr⟩

theorem arbitrary (hm : 1 < m) (ho : Odd m) (h1 : 0 < d) (n : ℕ) :
    ∃ h : ℕ, Odd h ∧ m^d ∣ h ∧ n < h ∧ (2*h+1).Prime ∧
      ∀ c : ℤ, (balanced m h c (flat d 1) ∧ flat d 1 ∉ build m h d c) ∧
        (∀ b : ℤ, ∃ U : Row d, balanced m h c U ∧ (U none).eval (-1) = b) ∧
        (∀ U V : Row d, balanced m h c U → balanced m h c V →
          (U-V ∈ build m h d c ↔ (m : ℤ) ∣ (U none).eval (-1)-(V none).eval (-1))) ∧
        (∀ U : Row d, balanced m h c U → zeroRead m U →
          ∃ P Q R : Row d, small m h c P ∧ small m h c Q ∧ small m h c R ∧ U = P+Q+R) := by
  obtain ⟨h,hh,hd,hl,hp⟩ := primes hm ho d n
  exact ⟨h,hh,hd,hl,hp,classify hm hh hd h1⟩

end
end CycleRead
