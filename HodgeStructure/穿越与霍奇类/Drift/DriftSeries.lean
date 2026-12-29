import DriftOrder
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

noncomputable section
namespace MovingPole
open PowerSeries
open scoped Polynomial
variable {A : Type*} [CommRing A] [IsLocalRing A]
variable {p q : A⟦X⟧} {d h n : ℕ}

def central (q : A⟦X⟧) : ℕ := (q.map (IsLocalRing.residue A)).order.toNat

theorem centralPow (q : A⟦X⟧) (n : ℕ) : central (q^n) = n * central q := by
  unfold central
  rw [map_pow,order_pow,nsmul_eq_mul,ENat.toNat_mul,ENat.toNat_natCast]

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

theorem smallMultiple {r : A[X]} (hg : q.map (IsLocalRing.residue A) ≠ 0)
    (hr : r.degree < ↑(central q)) (hd : q ∣ (r : A⟦X⟧)) : r = 0 := by
  obtain ⟨x,hx⟩ := hd
  have hy := IsWeierstrassDivisor.of_map_ne_zero hg
  have he : q * 0 + r = q * x + (↑(0 : A[X]) : A⟦X⟧) := by simp [hx]
  exact (IsWeierstrassDivisorAt.eq_of_mul_add_eq_mul_add hy
    hr (by simp) he).2

theorem smallPower {r : A[X]} (hg : q.map (IsLocalRing.residue A) ≠ 0)
    (hr : r.degree < ↑(central q))
    (hn : central q * (d-1) < n)
    (hd : q^(n+1-d) ∣ (r : A⟦X⟧)^n) : r^n = 0 := by
  by_cases hz : r = 0
  · rw [hz,zero_pow (show n ≠ 0 by omega)]
  have hnr := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hr
  have hm : n * r.natDegree < (n+1-d) * central q := by
    have h := Nat.mul_le_mul_left n hnr
    rw [Nat.mul_succ] at h
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right (central q) (show n-(d-1) ≤ n+1-d by omega))
    rw [Nat.mul_comm _ (central q),Nat.mul_sub,Nat.mul_comm (central q) n]
    omega
  refine smallMultiple (q := q^(n+1-d)) (by rw [map_pow];exact pow_ne_zero _ hg) ?_ ?_
  · rw [centralPow]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt Polynomial.natDegree_pow_le hm)
  · rwa [Polynomial.coe_pow]


theorem powerRemainder (hg : q.map (IsLocalRing.residue A) ≠ 0)
    (hm : Relation d p q) : ∃ a r, p.IsWeierstrassDivision q a r ∧
        r^(central q * (d-1) + 1) = 0 := by
  obtain ⟨a,r,hr⟩ := exists_isWeierstrassDivision p hg
  refine ⟨a,r,hr,smallPower hg hr.degree_lt (Nat.lt_succ_self _) ?_⟩
  have he : p - q*a = (↑r : A⟦X⟧) := by rw [hr.eq_mul_add,add_sub_cancel_left]
  rw [← he]
  exact shiftedPower hm a _

end MovingPole
