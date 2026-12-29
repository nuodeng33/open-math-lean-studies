module

public import LogRank.PairBandTest

/-! A signed weight may be chosen after the band. The bound tracks its signed mean and charges only its exceptional mass. -/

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

theorem neg_short (h : opLE M t) : opLE (-M) t := by
  intro v
  simpa only [test,neg_mulVec,neg_dotProduct,dotProduct_neg,neg_neg] using h v

theorem Band.signed [Nonempty X] (h : Band z a b ε n) (he : 0 ≤ ε)
    (hm : opLE M t) (ht : 0 ≤ t) (hg : ∀ i, |g i| ≤ 1) :
    mean (fun i => g i * quad M (z i)) ≤
      t * (|mean g|+2*ε+4*PairLaw.tiny n) := by
  let r := fun i => max (g i) 0
  let s := fun i => max (-g i) 0
  have hr (i : X) : r i ≤ 1 := max_le (abs_le.mp (hg i)).2 zero_le_one
  have hs (i : X) : s i ≤ 1 := max_le (neg_le.mp (abs_le.mp (hg i)).1) zero_le_one
  have h₀ := h.weighted he hm ht (g := r) (fun _ => le_max_right _ _) hr
  have h₁ := h.weighted he (neg_short hm) ht (g := s) (fun _ => le_max_right _ _) hs
  have heq (i : X) : quad (-M) (z i) = -quad M (z i) := by rw [quad,quad,neg_mulVec,dotProduct_neg]
  simp only [heq,mul_neg,mean,avg_neg] at h₁
  have hu (i : X) : g i = r i-s i := by
    unfold r s
    rcases le_total 0 (g i) with h'|h'
    · rw [max_eq_left h',max_eq_right (neg_nonpos.mpr h'),sub_zero]
    rw [max_eq_right h',max_eq_left (neg_nonneg.mpr h'),zero_sub,neg_neg]
  have hv : |mean (fun i => quad M (z i))| ≤ t :=
    (abs_mean _).trans (PairLaw.cap fun i => inside_test hm ht (h.unit i))
  have h₂ := (le_abs_self (mean g * mean (fun i => quad M (z i)))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _)))
  rw [show g = fun i => r i-s i from funext hu] at h₂ ⊢
  simp only [sub_mul,diff] at h₂ ⊢
  have h₃ := mul_le_of_le_one_right (mul_nonneg he ht) (PairLaw.cap hr)
  have h₄ := mul_le_of_le_one_right (mul_nonneg he ht) (PairLaw.cap hs)
  unfold mean at *
  linarith only [h₀,h₁,h₂,h₃,h₄]

end LogRank.PairBand
