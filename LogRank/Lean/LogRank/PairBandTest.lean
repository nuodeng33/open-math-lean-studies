module

public import LogRank.PairBandLocal

/-! Weighted quadratic measurements are controlled by the covariance bound, without a bound on their output rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw BinaryGrowth
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype Z] {P Q M : Matrix Z Z ℝ} {z : Matrix X Z ℝ}
variable [Fintype X] {S : Finset X}

variable {g : X → ℝ}

theorem inside_test (hm : opLE M t) (ht : 0 ≤ t) {v : Z → ℝ} (hv : v ⬝ᵥ v ≤ 1) :
    |quad M v| ≤ t := by
  apply le_of_sq_le_sq _ ht
  rw [sq_abs]
  have h₀ := (hm v).trans (mul_le_of_le_one_right (sq_nonneg _) hv)
  exact (cs v (M *ᵥ v)).trans ((mul_le_mul_of_nonneg_left h₀ (nn v)).trans
    (mul_le_of_le_one_left (sq_nonneg _) hv))

theorem Band.weighted [Nonempty X] (h : Band z a b ε n) (he : 0 ≤ ε)
    (hm : opLE M t) (ht : 0 ≤ t) (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, g i ≤ 1) :
    mean (fun i => g i*quad M (z i)) ≤
      (mean (fun i => quad M (z i))+ε*t)*mean g + 2*t*PairLaw.tiny n := by
  let v := fun i => quad M (z i)
  have hv (i : X) := abs_le.mp (inside_test hm ht (h.unit i))
  have hh (S : Finset X) (hS : PairLaw.tiny n ≤ prob S) :
      Moment.avg S (fun i => v i+t) ≤ (mean v+ε*t)+t := by
    rw [avg_add,avg_const (PairLaw.nonempty hS)]
    have hx := h.tracks S (subset_univ _) (PairLaw.nonempty hS)
      (by rw [card_univ];exact big_iff.mp hS) M t ht hm
    change |Moment.avg S v - mean v| ≤ _ at hx
    linarith only [(abs_le.mp hx).2]
  have ha : 0 ≤ mean v+ε*t+t := by
    have hm' : -t ≤ mean v := (PairLaw.const (X := X) (-t)).ge.trans (PairLaw.mono fun i => (hv i).1)
    linarith only [hm',mul_nonneg he ht]
  have hr := weight ha (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht)
    (fun i => show v i+t ≤ 2*t by linarith only [show v i ≤ t from (hv i).2]) hh hg hu
  change mean (fun i => g i*v i) ≤ (mean v+ε*t)*mean g+2*t*PairLaw.tiny n
  simp only [mul_add,plus,times'] at hr
  linarith only [hr]

end LogRank.PairBand
