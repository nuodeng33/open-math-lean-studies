import LbLabels

namespace LabelBudget
open Finset

def price (s r : ℕ) := s * tri (r / s) + r % s * (r / s + 1)
def lane (s r i : ℕ) := r / s + if i < r%s then 1 else 0
def labels (s r i : ℕ) := range (lane s r i)

theorem price_id (s r : ℕ) : (r/s+1)*r = price s r + s*tri (r/s) := by
  have aux (a c : ℕ) : (a+1)*(s*a+c) =
      s*tri a + c*(a+1) + s*tri a := by
    have h := congrArg (s * ·) (twice a)
    nlinarith
  simpa only [Nat.div_add_mod,price] using aux (r/s) (r%s)

theorem load {s r : ℕ} (hs : 0 < s) :
    ∑ i ∈ range s, #(labels s r i) = r := by
  have hf : (range s).filter (· < r%s) = range (r%s) := by
    ext i
    have := Nat.mod_lt r hs
    simp only [mem_filter,mem_range]
    omega
  simp only [labels,lane,card_range,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [sum_boole,hf,card_range]
  simpa using Nat.div_add_mod r s

theorem format (s r i : ℕ) :
    #(labels s r i) = r / s ∨ #(labels s r i) = r / s + 1 := by
  simp only [labels,card_range,lane]
  split <;> omega

theorem lane_max {s r b : ℕ} (hs : 0 < s) (fit : r ≤ s*b) (i : ℕ) :
    #(labels s r i) ≤ b := by
  simp only [labels,card_range,lane]
  have h := Nat.div_add_mod r s
  by_contra! n
  by_cases e : b < r/s
  · have hl := Nat.mul_lt_mul_of_pos_left e hs
    omega
  · have eq : r / s = b := by split at n <;> omega
    rw [eq] at h
    split at n <;> omega

theorem local_bound (a : ℕ) (w : Finset ℕ) :
    (a+1)*#w ≤ weight w + tri a ∧
    ((a+1)*#w = weight w + tri a ↔
      w = range #w ∧ (#w = a ∨ #w = a+1)) := by
  obtain ⟨hle,heq⟩ := tangent a #w
  obtain ⟨d,c⟩ := dense w
  refine ⟨by omega,fun h => ⟨c (by omega),heq.mp (by omega)⟩,?_⟩
  rintro ⟨hw,h⟩
  rw [heq.mpr h]
  exact congrArg (· + tri a) (congrArg weight hw).symm

theorem minimum {s r : ℕ} (w : ℕ → Finset ℕ)
    (hw : ∑ i ∈ range s, #(w i) = r) :
    price s r ≤ ∑ i ∈ range s, weight (w i) ∧
    (price s r = ∑ i ∈ range s, weight (w i) ↔
      ∀ i ∈ range s, w i = range #(w i) ∧
        (#(w i) = r/s ∨ #(w i) = r/s+1)) := by
  have bound : ∀ i ∈ range s, (r/s+1)*#(w i) ≤ weight (w i)+tri (r/s) :=
    fun i _ => (local_bound _ _).1
  have e := sum_eq_sum_iff_of_le bound
  have l := sum_le_sum bound
  rw [← mul_sum,hw,price_id,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul] at e l
  simp only [Nat.cast_id] at e l
  refine ⟨by omega,?_⟩
  have h : price s r = ∑ i ∈ range s, weight (w i) ↔
      ∀ i ∈ range s, (r/s+1)*#(w i) = weight (w i)+tri (r/s) := by
    rw [← e]
    omega
  rw [h]
  exact forall_congr' fun i => forall_congr' fun _ => (local_bound _ _).2

theorem attained {s r : ℕ} (hs : 0 < s) :
    price s r = ∑ i ∈ range s, weight (labels s r i) := by
  apply (minimum _ (load hs)).2.mpr
  intro i _
  exact ⟨by simp [labels],format _ _ _⟩

end LabelBudget
