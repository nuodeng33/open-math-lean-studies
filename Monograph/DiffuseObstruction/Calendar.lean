module

public import DiffuseObstruction.Range

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

variable {n h R j t r p K : ℕ} {γ C₀ C η : ℝ}

lemma Parameters.gates (par : Parameters K h R j γ C₀ C η)
    (early : (p:ℝ) ≤ (1-γ)*n) :
    p+(K+2)*Scale.first n h ≤ n := by
  have ne : 0 ≤ γ := by
    have ht := par.early
    by_contra! bad
    linarith only [ht,mul_nonpos_of_nonpos_of_nonneg bad.le
      (Nat.cast_nonneg (α := ℝ) h),Nat.cast_nonneg (α:=ℝ) K]
  have lo : (h:ℝ)*Scale.first n h ≤ n := by exact_mod_cast Nat.mul_div_le n h
  have cnt : (p:ℝ)+(K+2)*(Scale.first n h:ℝ) ≤ n := by
    linarith only [early,mul_le_mul_of_nonneg_left lo ne,
      mul_le_mul_of_nonneg_right par.early (Nat.cast_nonneg (α:=ℝ) (Scale.first n h))]
  exact_mod_cast cnt

def slots (n h t p : ℕ) (fees : ℕ → ℕ) :=
  (Ico p (cut n h)).filter fun i => fees i < allowance n h t

theorem calendar (par : Parameters K h R j γ C₀ C η) (w : Window K h R j n t)
    (early : (p:ℝ) ≤ (1-γ)*n) (gap : ((totalCost n-r:ℕ):ℝ)*SecondTerm.T n ≤ K*(n:ℝ)^2)
    (fees : ℕ → ℕ) (le : r + ∑ i ∈ range n, fees i ≤ totalCost n) :
    ∃ g, Timeline fees p (cut n h) (allowance n h t) (slots n h t p fees).card g ∧
      Scale.first n h ≤ (slots n h t p fees).card := by
  have sz := par.gates early
  rw [Nat.add_mul] at sz
  have start : p ≤ cut n h := by unfold cut;omega
  let I := Ico p (cut n h)
  let bad := I.filter fun i => ¬ fees i < allowance n h t
  have missing : bad.card ≤ K*Scale.first n h := by
    apply Nat.le_of_mul_le_mul_right _ w.scale.slot_pos
    calc
      _ = ∑ _ ∈ bad, allowance n h t := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ bad, fees i := sum_le_sum fun _ hi => not_lt.mp (mem_filter.mp hi).2
      _ ≤ ∑ i ∈ range n, fees i := by
        refine sum_le_sum_of_subset ?_
        intro i hi
        exact mem_range.mpr ((mem_Ico.mp (mem_filter.mp hi).1).2.trans_le (Nat.sub_le n _))
      _ ≤ totalCost n-r := by omega
      _ ≤ _ := w.quota gap
  have bound (i : ℕ) (hi : i ∈ slots n h t p fees) :
      p ≤ i ∧ i < cut n h ∧ fees i ≤ allowance n h t := by
    obtain ⟨hit,low⟩ := mem_filter.mp hi
    exact ⟨(mem_Ico.mp hit).1,(mem_Ico.mp hit).2,low.le⟩
  obtain ⟨g,good⟩ := timeline start bound
  refine ⟨g,good,?_⟩
  have count : (slots n h t p fees).card+bad.card = cut n h-p := by
    rw [←Nat.card_Ico]
    exact card_filter_add_card_filter_not ..
  unfold cut at count
  omega

end
end MultiplicationBudget.DiffuseObstruction
