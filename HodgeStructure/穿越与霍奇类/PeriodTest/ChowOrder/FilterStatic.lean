import FilterOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! For a fixed list of orders, constant branches already force a larger cost. -/
namespace FilterOrder
open Finset

variable {m k b : ℕ}

def Static (m k b : ℕ) : Prop :=
  ∃ r : Fin k → Rank m, ∀ i, (∑ t, ((r t i).val + 1)) ≤ b

theorem twice (r : Rank m) (hm : 0 < m) :
    (∑ i, ((r i).val + 1))*2 = m*(m+1) := by
  rw [sum_add_distrib, Equiv.sum_comp r Fin.val, Fin.sum_univ_eq_sum_range (fun i ↦ i),
    Nat.add_mul, sum_range_id_mul_two]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [hn,Nat.succ_sub_one,Nat.succ_eq_add_one]
  ring

theorem static_lower (hm : 0 < m) (h : Static m k b) : k*(m+1) ≤ 2*b := by
  obtain ⟨r,hr⟩ := h
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    m * (k*(m+1)) = ∑ _ : Fin k, m*(m+1) := by
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      ring
    _ = ∑ t, (∑ i, ((r t i).val+1))*2 := sum_congr rfl (fun t _ ↦ (twice (r t) hm).symm)
    _ = (∑ i, ∑ t, ((r t i).val+1))*2 := by rw [← sum_mul,sum_comm]
    _ ≤ (∑ _ : Fin m, b)*2 := Nat.mul_le_mul_right 2 (sum_le_sum (fun i _ ↦ hr i))
    _ = m*(2*b) := by
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      ring

theorem strict_gap (hm : 2 ≤ m) (hk : 2 ≤ k) :
    Can (m+k) (k+1) (fun _ : Fin m ↦ 0) ∧ ¬Static m (k+1) (m+k) := by
  refine ⟨(optimal (by omega) _ _).mpr le_rfl, ?_⟩
  intro h
  have forced := static_lower (by omega) h
  have pos := Nat.mul_pos (show 0 < k - 1 by omega) (show 0 < m - 1 by omega)
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [ha,hd,Nat.succ_sub_one,Nat.succ_sub_one] at pos
  rw [ha,hd,Nat.succ_eq_add_one,Nat.succ_eq_add_one] at forced
  ring_nf at forced
  omega

end FilterOrder