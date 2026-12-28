module

public import LogRank.CutPower

/-! A monochromatic block contributes its relative area to the power t. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open scoped Classical
variable [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem cut_on {f : X → Y → Bool} {A : Finset X} {B : Finset Y} {b : Bool}
    (hf : ∀ i ∈ A, ∀ j ∈ B, f i j = b) (ht : Even t)
    (a : Fin t → X) (ha : ∀ i, a i ∈ A) : cutMean f B a = frac B := by
  have he (y : Y) (hy : y ∈ B) : (∏ i, sign (f (a i) y)) = 1 := by
    simp only [fun i => hf _ (ha i) _ hy,prod_const,card_univ,Fintype.card_fin]
    cases b
    · exact ht.neg_one_pow
    exact one_pow _
  have hh (y : Y) : (if y ∈ B then ∏ i, sign (f (a i) y) else 0) =
      if y ∈ B then (1:ℝ) else 0 := by
    split
    next h => exact he y h
    next => rfl
  unfold cutMean avg
  simp only [hh,sum_boole,filter_mem_eq_inter,univ_inter,frac]

theorem block_le {f : X → Y → Bool} {A : Finset X} {B : Finset Y} {b : Bool}
    (hf : ∀ i ∈ A, ∀ j ∈ B, f i j = b) (ht : Even t) :
    (frac A * frac B)^t ≤ moment f t := by
  apply le_trans _ (cut_power_le f B ht)
  rw [mul_pow,← avg_list,← avg_mul_right]
  apply avg_le
  intro a
  split
  next ha => rw [one_mul,cut_on hf ht a ha]
  next =>
    rw [zero_mul]
    exact ht.pow_nonneg _

end LogRank.ParityGrid
