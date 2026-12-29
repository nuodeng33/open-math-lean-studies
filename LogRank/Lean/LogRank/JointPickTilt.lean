module

public import LogRank.ColumnCostCriterion

/-! An arbitrary linear functional of the empirical distribution can be added to row selection. Its contribution cancels between a set and its complement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointPick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real StatePick
variable {t L s ε θ : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {z : Matrix X Z ℝ} {S T : Finset X} {g : X → ℝ} {a : ℝ}

def Tilts (z : Matrix X Z ℝ) (t : ℝ) (T : Finset X) (g : X → ℝ) (a : ℝ) : Prop :=
  ∀ S ⊆ T, S.Nonempty →
    merit z t S - a*Moment.avg S g ≤ merit z t T - a*Moment.avg T g

omit [Fintype X] in
theorem Tilts.credit (h : Tilts z t T g a) (hs : S ⊆ T) :
    S.card*(t*(view z S).val) - a*(∑ i ∈ S, g i) ≤
      S.card*(t*(view z T).val-a*Moment.avg T g)+T.card-S.card := by
  by_cases hn : S.Nonempty
  · have ha := card_pos hn
    have hb := card_pos (hn.mono hs)
    have hl := log_le_sub_one_of_pos (div_pos hb ha)
    rw [log_div hb.ne' ha.ne'] at hl
    have ht := h S hs hn
    unfold merit at ht
    have he := mul_le_mul_of_nonneg_left
      (show t*(view z S).val-a*Moment.avg S g-(t*(view z T).val-a*Moment.avg T g) ≤
        T.card/(S.card:ℝ)-1 by linarith only [ht,hl]) ha.le
    rw [mul_sub,mul_sub,mul_left_comm (S.card:ℝ) a,Moment.avg_times hn,
      mul_sub,mul_sub,mul_div_cancel₀ _ ha.ne'] at he
    linarith only [he]
  simp [not_nonempty_iff_eq_empty.mp hn]

omit [Fintype X] in
theorem Tilts.stable (h : Tilts z t T g a) (ht : 0 ≤ t) (hs : S ⊆ T) (hn : S.Nonempty) :
    t * mass ((view z S).rt - (view z T).rt) ≤ 1 + log ((T.card:ℝ)/S.card) := by
  have hh := h S hs hn
  unfold merit at hh
  rw [log_div (card_pos (hn.mono hs)).ne' (card_pos hn).ne']
  have hu := mul_le_mul_of_nonneg_left (avg_cut z hs) ht
  have he : ((T\S).card:ℝ) = T.card - (S.card:ℝ) := by
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  have hv := h.credit (S := T\S) sdiff_subset
  rw [he] at hu hv
  have hx := sum_sdiff (f := g) hs
  rw [← Moment.avg_times hn,← Moment.avg_times (hn.mono hs) g] at hx
  apply le_of_mul_le_mul_left _ (card_pos hn)
  linarith only [hu,hv,mul_le_mul_of_nonneg_left hh (card_pos hn).le,congrArg (a * ·) hx]

end LogRank.JointPick
