import LbBudget
import Mathlib.Data.Nat.Find

namespace LabelBudget
open Finset

def capacity (n : ℕ) := Nat.findGreatest (fun j => j*(j+1) ≤ n) n

theorem room {n j : ℕ} : j ≤ capacity n ↔ 2*tri j ≤ n := by
  constructor
  · intro h
    have et : capacity n * (capacity n + 1) ≤ n :=
      Nat.findGreatest_spec (P := fun v => v*(v+1) ≤ n) (m := 0) (Nat.zero_le n) (by simp)
    rw [← twice] at et
    exact (Nat.mul_le_mul_left _ (tri_le h)).trans et
  · intro h
    rw [twice] at h
    exact Nat.le_findGreatest (by nlinarith) h

theorem fill (f : ℕ → ℕ) (n s p : ℕ)
    (fit : ∀ i ∈ range s, f i + f i ≤ n)
    (low : ∑ i ∈ range s, f i ≤ p)
    (high : p + ∑ i ∈ range s, f i ≤ n*s) :
    ∃ w : ℕ → ℕ, (∑ i ∈ range s, w i = p) ∧
      ∀ i ∈ range s, f i ≤ w i ∧ w i + f i ≤ n := by
  induction s generalizing p with
  | zero =>
    simp only [range_zero,sum_empty,Nat.mul_zero] at high
    exact ⟨fun _ => 0,by simp; omega,by simp⟩
  | succ s ih =>
    have f' := fit s (mem_range.mpr (by omega))
    have fs : ∀ i ∈ range s, f i + f i ≤ n :=
      fun i hi => fit i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)))
    have l := sum_le_sum fs
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at l
    simp only [Nat.cast_id,Nat.mul_comm s] at l
    rw [sum_range_succ] at low high
    rw [Nat.mul_succ] at high
    set a := ∑ i ∈ range s, f i
    set q := min (p-f s) (n*s-a)
    obtain ⟨w,hw,hw'⟩ := ih q fs (by omega) (by omega)
    let w' (i : ℕ) := if i=s then p-q else w i
    have e : ∀ i ∈ range s, w' i = w i := by
      intro i hi
      exact ite_eq_right (ne_of_lt (mem_range.mp hi))
    refine ⟨w',?_,?_⟩
    · rw [sum_range_succ,sum_congr rfl e,hw]
      simp only [w',ite_true]
      omega
    · intro i hi
      by_cases eq : i=s
      · simp only [w',eq,ite_true]
        omega
      · have hi' : i ∈ range s := by simp only [mem_range] at hi ⊢; omega
        rw [e i hi']
        exact hw' i hi'

end LabelBudget
