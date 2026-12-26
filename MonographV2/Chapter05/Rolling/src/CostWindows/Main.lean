module

public import CostWindows.Candidates

@[expose] public section
namespace MultiplicationBudget.CostWindows
open ReverseBounds StableProfiles CostFlatness CostTransport Finset MeasureTheory Filter
noncomputable section

variable {P : Sample} {i j m n d : ℕ} {A : Set ℝ} {K θ : ℝ} {c : ℕ → ℝ}

def surcharge (P : Sample) (c : ℕ → ℝ) := ∑ k ∈ P.s, (c k-P.c k)

theorem localized (area : Supports P P.s A) (lower : Barrier P i m d)
    (upper : Barrier P j n d) (kpos : 0 ≤ K) (hc : ∀ k ∈ P.s, P.c k ≤ c k) :
    ∃ Y ⊆ window P.s i j, (window P.s i j).card ≤ Y.card+2*d ∧
      let B := A ∩ Set.Ioc (level m) (level n)
      Supports (resize P c hc) Y B ∧ amount (resize P c hc) Y B K ≤
        amount P P.s A K + 4*K*d + surcharge P c := by
  obtain ⟨Y,sub,card,ok,cap⟩ := middle area lower upper kpos
  refine ⟨Y,sub,card,ok.resize hc,?_⟩
  rw [restore]
  have member : Y ⊆ P.s := sub.trans (filter_subset ..)
  exact add_le_add cap (sum_le_sum_of_subset_of_nonneg member
    (fun k hk _ => sub_nonneg.mpr (hc k hk)))

/-- A window with at most one quarter lost after localization
and sufficiently small total excess cannot be deficient. -/
theorem qualified (W : Finset ℕ) (area : Supports P P.s A)
    (lower : Barrier P i m d) (upper : Barrier P j n d)
    (one : 1 ≤ K) (hc : ∀ k ∈ P.s, P.c k ≤ c k)
    (pos : 0 < θ) (le : θ ≤ 2)
    (eligible : window P.s i j ⊆ W)
    (many : 3*W.card + 8*d ≤ 4*(window P.s i j).card)
    (fit : amount P P.s A K + 4*K*d + surcharge P c ≤ margin θ*(3*W.card/4*K)) :
    θ*W.card/8 ≤ (candidates W c K θ).card := by
  classical
  rcases eq_empty_or_nonempty W with rfl|liveW
  · simp [candidates]
  have kp := zero_le_one.trans one
  obtain ⟨Y,sub,size,ok,cap⟩ := localized area lower upper kp hc
  have inside : Y ⊆ W := sub.trans eligible
  have small : 3*W.card ≤ 4*Y.card := by omega
  have realSize : 3*(W.card:ℝ) ≤ 4*Y.card := by exact_mod_cast small
  have live : Y.Nonempty := card_pos.mp (by have := card_pos.mpr liveW;omega)
  have member : Y ⊆ (resize P c hc).s := sub.trans (filter_subset ..)
  let B := A ∩ Set.Ioc (level m) (level n)
  have bound : amount (resize P c hc) Y B K ≤ margin θ*((Y.card:ℝ)*K) := by
    apply (cap.trans fit).trans
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [realSize]) kp)
      (by unfold margin;positivity)
  have hits : 3*θ*Y.card ≤ 16*((candidates Y c K θ).card:ℝ) :=
    abundance (ok.part member) one live pos le bound
  have few : candidates Y c K θ ⊆ candidates W c K θ := filter_subset_filter _ inside
  have counts := Nat.cast_le (α := ℝ) |>.mpr (card_le_card few)
  linarith only [hits,counts,mul_le_mul_of_nonneg_left realSize pos.le,
    Nat.cast_nonneg (α := ℝ) (candidates W c K θ).card]

end
end MultiplicationBudget.CostWindows
