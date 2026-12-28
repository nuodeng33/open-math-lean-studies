module

public import OriginalBlocks.Expose
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace MultiplicationBudget.OriginalBlocks
open Finset
noncomputable section

def minLabel {m n : ℕ} (l : Fin (n+1) → Fin m) : Fin m :=
  (univ.image l).min' ⟨l 0,mem_image_of_mem _ (mem_univ _)⟩

lemma minLabel_le {m n : ℕ} (l : Fin (n+1) → Fin m) (j : Fin (n+1)) :
    minLabel l ≤ l j := min'_le _ _ (mem_image_of_mem _ (mem_univ _))

lemma minLabel_hit {m n : ℕ} (l : Fin (n+1) → Fin m) :
    ∃ j, l j = minLabel l := by
  have h := min'_mem (univ.image l) ⟨l 0,mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨j,_,h⟩ := mem_image.mp h
  exact ⟨j,h⟩

def labelWeight {m q : ℕ} (w : Fin m → ℝ) (l : Fin q → Fin m) := ∏ j, w (l j)

lemma labelWeight_nonneg {m q : ℕ} (w : Fin m → ℝ) (hw : ∀ i,0 ≤ w i) (l : Fin q → Fin m) :
    0 ≤ labelWeight w l := prod_nonneg fun _ _ => hw _

lemma tail_product {m q : ℕ} (w : Fin m → ℝ) (j : Fin m) :
    (∑ l : Fin q → Fin m, if ∀ k, j ≤ l k then labelWeight w l else 0) =
      (∑ i ∈ univ with j ≤ i, w i)^q := by
  classical
  rw [sum_filter,Fintype.sum_pow]
  apply sum_congr rfl
  intro l hl
  by_cases h : ∀ k, j ≤ l k
  · rw [ite_eq_left h]
    unfold labelWeight
    exact prod_congr rfl fun k _ => (ite_eq_left (h k)).symm
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨k,hk⟩ := h
  exact (prod_eq_zero (mem_univ k) (ite_eq_right (not_le.mpr hk))).symm

lemma tail_mass {m n : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∑ i, w i = 1) (d : ℝ) (hd : ∀ i, d ≤ w i) (j : Fin m) :
    (∑ l : Fin (n+1) → Fin m, if minLabel l = j then labelWeight w l else 0) ≤
      Real.exp (-((n+1:ℕ):ℝ)*(j:ℝ)*d) := by
  classical
  have hsum : (j:ℝ)*d ≤ ∑ i ∈ univ with i<j, w i := by
    have h := sum_le_sum (s:=univ.filter fun i : Fin m => i<j) (fun i hi => hd i)
    rw [sum_const,nsmul_eq_mul] at h
    have hcard : (univ.filter fun i : Fin m => i<j) = Iio j := by ext i; simp
    rw [hcard,Fin.card_Iio] at h
    rw [hcard]
    exact h
  have htail : (∑ i ∈ univ with j ≤ i, w i) ≤ 1-(j:ℝ)*d := by
    have h := sum_filter_add_sum_filter_not univ (fun i : Fin m => i<j) w
    simp only [not_lt,hm] at h
    linarith
  have hnon : 0 ≤ ∑ i ∈ univ with j ≤ i, w i := sum_nonneg fun i _ => hw i
  calc
    _ ≤ ∑ l : Fin (n+1) → Fin m, if ∀ k, j ≤ l k then labelWeight w l else 0 := by
      apply sum_le_sum
      intro l hl
      by_cases h : minLabel l = j
      · have hh : ∀ k, j ≤ l k := fun k => h ▸ minLabel_le l k
        rw [ite_eq_left h,ite_eq_left hh]
      · rw [ite_eq_right h]
        split
        · exact labelWeight_nonneg w hw l
        · exact le_rfl
    _ = _ := tail_product w j
    _ ≤ (Real.exp (-(j:ℝ)*d))^(n+1) := by
      apply pow_le_pow_left₀ hnon
      exact htail.trans (by linarith [Real.add_one_le_exp (-(j:ℝ)*d)])
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

end
end MultiplicationBudget.OriginalBlocks
