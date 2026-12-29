module

public import LogRank.PeriodScalar

/-! Simultaneous sampling for an entire function of a group parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [Nonempty J] [Nonempty I] [Nonempty G]
variable {F : G → I → Matrix J J ℝ}

abbrev Samples (k : ℕ) (I : Type) := Fin (sampleSize (2^k)) → I

def score (F : G → I → Matrix J J ℝ) (k : ℕ) (s : Samples k I) (y : G) :=
  ((deviation (F y) s)^(2*2^k)).trace

def unitPrice (J : Type) [Fintype J] (k : ℕ) :=
  (4096*((2^k:ℕ):ℝ))⁻¹^(2*2^k) * (Fintype.card J:ℝ)

def good (F : G → I → Matrix J J ℝ) (k : ℕ) :=
  univ.filter (fun s : Samples k I => avg univ (score F k s) ≤ 2 * unitPrice J k)

omit [Nonempty G] [Nonempty I] [Nonempty J] [Fintype G] in
theorem score_nn (hs : ∀ y i, (F y i)ᵀ = F y i) (s : Samples k I) (y : G) :
    0 ≤ score F k s y := by
  have h := trace_test (deviation_symm (hs y) s)
    (show en (0 : J → ℝ) ≤ 1 by simp [en]) k
  exact le_trans (by positivity) h

omit [Nonempty J] in
theorem mean_score (hc : ∀ y i, Contractive (F y i)) (k : ℕ) :
    avg univ (fun s : Samples k I => avg univ (score F k s)) ≤ unitPrice J k := by
  rw [avg_comm]
  apply avg_le univ_nonempty
  exact fun y _ => mean_price (hc y) (Nat.two_pow_pos k)

theorem good_half (hs : ∀ y i, (F y i)ᵀ = F y i)
    (hc : ∀ y i, Contractive (F y i)) (k : ℕ) :
    Fintype.card (Samples k I) ≤ 2 * (good F k).card :=
  avg_half (by unfold unitPrice; positivity)
    (fun s => avg_nonneg (fun y _ => score_nn hs s y)) (mean_score hc k)

omit [Nonempty I] [Nonempty G] [Nonempty J] [Fintype I] [Fintype G] in
theorem scaled_price (h : 2 * t * Fintype.card J ≤ 2^(2*2^k)) :
    t * (2 * unitPrice J k) ≤ (2048*((2^k:ℕ):ℝ))⁻¹^(2*2^k) := by
  have he : 2 * (t:ℝ) * Fintype.card J ≤ (2:ℝ)^(2*2^k) := by exact_mod_cast h
  unfold unitPrice
  rw [show (2048*((2^k:ℕ):ℝ))⁻¹ = 2 * (4096*((2^k:ℕ):ℝ))⁻¹ by
    push_cast;ring,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity))
  exact le_of_eq (by ring)

end LogRank.Periods
