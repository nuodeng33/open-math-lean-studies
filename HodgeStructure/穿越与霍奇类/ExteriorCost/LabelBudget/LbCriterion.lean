import LbPad

namespace LabelBudget
open Finset

/-- Rows of distinct labels. Label j has cost j+1. -/
def realizes (n s r p : ℕ) : Prop :=
  ∃ (w : ℕ → Finset ℕ) (u : ℕ → ℕ),
     (∑ i ∈ range s, #(w i) = r) ∧ (∑ i ∈ range s, u i = p) ∧
       ∀ i ∈ range s, weight (w i) ≤ u i ∧ u i + weight (w i) ≤ n

theorem necessary {n s r p : ℕ} (a : realizes n s r p) :
    r ≤ s*capacity n ∧ price s r ≤ p ∧ price s r + p ≤ n*s := by
  obtain ⟨w,u,hw,hu,fit⟩ := a
  have h1 := (minimum w hw).1
  have h2 : ∑ i ∈ range s, weight (w i) ≤ ∑ i ∈ range s, u i :=
    sum_le_sum fun i hi => (fit i hi).1
  have h3 : ∑ i ∈ range s, (u i + weight (w i)) ≤ ∑ _ ∈ range s, n :=
    sum_le_sum fun i hi => (fit i hi).2
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h3
  simp only [Nat.cast_id,Nat.mul_comm s] at h3
  refine ⟨?_,by omega,by omega⟩
  rw [← hw]
  have le : ∀ i ∈ range s, #(w i) ≤ capacity n := by
    intro i hi
    have hw' := fit i hi
    have hl := (dense (w i)).1
    exact room.mpr (by omega)
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using sum_le_sum le

theorem sufficient {n s r p : ℕ} (hs : 0<s)
    (a : r ≤ s*capacity n) (l : price s r ≤ p) (h : price s r + p ≤ n*s) :
    realizes n s r p := by
  have f : ∀ i ∈ range s,
      weight (labels s r i) + weight (labels s r i) ≤ n := by
    intro i _
    have hl := room.mp (lane_max hs a i)
    rw [labels,card_range,tri] at hl
    unfold labels
    omega
  rw [attained hs] at l h
  obtain ⟨w,hw,hw'⟩ := fill _ n s p f l (by omega)
  exact ⟨labels s r,w,load hs,hw,hw'⟩

theorem threshold {n s r p : ℕ} (hs : 0<s) :
    realizes n s r p ↔
      r ≤ s*capacity n ∧ price s r ≤ p ∧ price s r + p ≤ n*s :=
  ⟨necessary,fun ⟨a,l,h⟩ => sufficient hs a l h⟩

end LabelBudget
