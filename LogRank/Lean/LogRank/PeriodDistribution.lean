module

public import LogRank.PeriodSubgroup

/-! A quantile and an average of public shift costs both control exact communication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open LogRankConjecture
variable [Fintype X] [Fintype Y] {g : X → Spread.Word Y → Bool} {S : Finset (Spread.Word Y)}
  {b c L d r : ℕ}

def diff (g : X → Spread.Word Y → Bool) (a : Spread.Word Y) :=
  Translates.change (a+·) g

def price (g : X → Spread.Word Y → Bool) (a : Spread.Word Y) :=
  detCommComplexity (diff g a)

theorem quantile (hs : Fintype.card (Spread.Word Y) ≤ 2^b * S.card)
    (hc : ∀ a ∈ S, price g a ≤ c) :
    detCommComplexity g ≤ denseCost (height (commMatrix g).rank) b c :=
  (from_dense (Spread.binary_word Y) (binary_signs Y) hs
    (fun a ha => (computes_min (diff g a)).weaken (hc a ha))
    (r := (bitMatrix g).rank) le_rfl).cost_le

theorem average (hc : (∑ a, price g a) ≤ Fintype.card (Spread.Word Y) * c) :
    detCommComplexity g ≤ denseCost (height (commMatrix g).rank) 1 (2*(c+1)) := by
  have he : avg univ (fun a => (price g a:ℝ)) ≤ (c:ℝ)+1 := by
    rw [avg,card_univ,div_le_iff₀ (by positivity)]
    have hh : (∑ a, (price g a:ℝ)) ≤ (Fintype.card (Spread.Word Y):ℝ)*c := by
      exact_mod_cast hc
    linarith only [hh,Nat.cast_nonneg (α := ℝ) (Fintype.card (Spread.Word Y))]
  have hs := avg_half (by positivity : (0:ℝ)<c+1)
    (fun a => Nat.cast_nonneg (α := ℝ) (price g a)) he
  apply quantile (b := 1) (S := univ.filter fun a => (price g a:ℝ) ≤ 2*(c+1))
    (by simpa only [pow_one] using hs)
  intro a ha
  have := (mem_filter.mp ha).2
  exact_mod_cast this

theorem average_converse (g : X → Spread.Word Y → Bool) :
    (∑ a, price g a) ≤ Fintype.card (Spread.Word Y) * (2*detCommComplexity g) := by
  have he (a : Spread.Word Y) : price g a ≤ 2*detCommComplexity g := by
    rw [two_mul]
    exact public_bound g (a+·)
  simpa using sum_le_card_nsmul univ (price g) _ (fun a _ => he a)

end LogRank.Periods
