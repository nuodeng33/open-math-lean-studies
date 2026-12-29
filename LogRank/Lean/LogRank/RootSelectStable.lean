module

public import LogRank.RootSelectChoice

/-! Stability under every sufficiently large restriction, with logarithmic dependence on its relative size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] {z : Matrix Y I ℝ} {S T : Finset Y}

theorem avg_split (z : Matrix Y I ℝ) (hs : S ⊆ T) :
    (S.card:ℝ)*gap (view z T) (view z S) ≤ 3*((T.card:ℝ)*value z T -
      (S.card:ℝ)*value z S - ((T\S).card:ℝ)*value z (T\S)) := by
  apply cut _ _ (view z (T\S)) (by positivity) (by positivity)
  · ext i j
    simp only [Matrix.add_apply,StatePick.avg_entry]
    rw [add_comm]
    exact sum_sdiff hs
  · rw [add_comm]; exact_mod_cast card_sdiff_add_card_eq_card hs

def Positive (z : Matrix Y I ℝ) (T : Finset Y) : Prop :=
  ∀ S ⊆ T, S.Nonempty → 0 < value z S

theorem Good.credit (h : Good z t T) (ht : 0 ≤ t)
    (hz : Positive z T) (hs : S ⊆ T) :
    (S.card:ℝ) * (t * (value z T - value z S)) ≤
      value z T * ((T.card:ℝ) - S.card) := by
  by_cases hn : S.Nonempty
  · have hS := StatePick.card_pos hn
    have hT := StatePick.card_pos (hn.mono hs)
    have hp := hz _ Subset.rfl (hn.mono hs)
    have hh := h.gain ht hs hn hp (hz _ hs hn)
    have hw := hh.trans (mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hT hS)) hp.le)
    refine (mul_le_mul_of_nonneg_left hw hS.le).trans_eq ?_
    rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ hS.ne',mul_one]
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul,sub_zero]
  exact mul_nonneg (budget_nn _) (Nat.cast_nonneg _)

theorem Good.stable (h : Good z t T) (ht : 0 ≤ t)
    (hz : Positive z T) (hs : S ⊆ T) (hn : S.Nonempty) :
    t * gap (view z T) (view z S) ≤
      3 * value z T * (1 + log ((T.card:ℝ)/S.card)) := by
  have hh := h.gain ht hs hn (hz _ Subset.rfl (hn.mono hs)) (hz _ hs hn)
  have hu := mul_le_mul_of_nonneg_left (avg_split z hs) ht
  have he : ((T\S).card:ℝ) = T.card - (S.card:ℝ) := by
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  have hv := h.credit ht hz (S := T\S) sdiff_subset
  rw [he] at hu hv
  apply le_of_mul_le_mul_left _ (StatePick.card_pos hn)
  linarith only [hu,hv,mul_le_mul_of_nonneg_left hh (StatePick.card_pos hn).le]

end LogRank.RootSelect
