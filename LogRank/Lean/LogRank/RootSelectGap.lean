module

public import LogRank.RootSelectSupport

/-! The two-thirds spectral cost controls a weighted root difference for each part of a split. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] {M N : Matrix I I ℝ}
variable (V : StatePick.View M) (W : StatePick.View N)

theorem step (hs : Supported V W) :
    gap V W ≤ level V + 2*(weight V * N).trace - 3*level W := by
  rw [gap_eq,price_trace V W,level,level,RootPrice.budget,RootPrice.budget,
    ← V.first W (fun i => roots V i ^ 2),← V.second W (fun j => roots W j ^ 2)]
  simp only [Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  exact weighted (roots_nn V i) (roots_nn W j) (cube V i) (cube W j)
    (sq_nonneg _) (hs i j)

theorem price_cut {K : Matrix I I ℝ} (U : StatePick.View K)
    (ht : 0 ≤ t) (hc : 0 ≤ c) (he : t • N + c • K = s • M) :
    t * gap V W ≤ t * (level V + 2*(weight V * N).trace - 3*level W) := by
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (step V W (supports V W U h hc he)) ht

theorem cut {K : Matrix I I ℝ} (U : StatePick.View K)
    (ht : 0 ≤ t) (hc : 0 ≤ c) (he : t • N + c • K = s • M) (hu : t + c = s) :
    t*gap V W ≤ 3*(s*level V - t*level W - c*level U) := by
  have heq := congrArg (fun A : Matrix I I ℝ => (weight V*A).trace) he
  simp only [Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,charge] at heq
  subst s
  linarith only [price_cut V W U ht hc he,price_cut V U W hc ht
    ((add_comm _ _).trans he),heq,mul_nonneg hc
      (show 0 ≤ gap V U from mass_nn _)]

end LogRank.RootSelect
