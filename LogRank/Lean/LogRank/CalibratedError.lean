module

public import LogRank.DeficitPower

/-! A rectangle whose error density cannot be decreased cheaply.
The deficit is measured against the full column count. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {K p : ℕ} {e : ℝ}

def rate (f : X → Y → Bool) (b : Bool) (A : Finset X) (T : Finset Y) : ℝ :=
  (misses f A T b:ℝ) / (A.card*T.card:ℝ)

structure Calibrated (f : X → Y → Bool) (b : Bool) (K p : ℕ) (e : ℝ) : Prop where
  pos : 0 < e
  half : 2*e ≤ 1
  exact_rate : rate f b univ univ = e
  control : ∀ (A : Finset X) (T : Finset Y), A.Nonempty → T.Nonempty →
    (A.card:ℝ)*T.card ≤ Fintype.card X*(Fintype.card Y:ℝ) *
      (max (1/2) (rate f b A T/e))^exponent K p

def gap (f : X → Y → Bool) (b : Bool) (K : ℕ) (e : ℝ)
    (T : Finset Y) (x : X) : ℝ :=
  (K:ℝ) * ((T.card:ℝ) - (∑ y ∈ T, SparsePhase.error f b x y)/e) / Fintype.card Y

omit [Fintype X] in
theorem gap_sum (A : Finset X) (T : Finset Y) :
    (∑ x ∈ A, gap f b K e T x) =
      K*((A.card:ℝ)*T.card - (misses f A T b:ℝ)/e) / Fintype.card Y := by
  simp only [gap,← sum_div,← mul_sum,sum_sub_distrib,SparsePhase.count,
    sum_const,nsmul_eq_mul]

omit [Fintype X] in
theorem gap_avg [Nonempty Y] (he : 0 < e)
    {A : Finset X} {T : Finset Y} (ha : A.Nonempty) (ht : T.Nonempty)
    {s : ℝ} (hs : ∀ x ∈ A, s ≤ gap f b K e T x) :
    s ≤ K*((T.card:ℝ)/Fintype.card Y)*(1-rate f b A T/e) := by
  have hg := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul,gap_sum] at hg
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hq : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  apply le_of_mul_le_mul_left _ hp
  apply hg.trans_eq
  unfold rate
  field_simp

theorem Calibrated.zero_sum [Nonempty X] [Nonempty Y] (h : Calibrated f b K p e) :
    ∑ x, gap f b K e univ x = 0 := by
  have hd := h.exact_rate
  simp only [rate,card_univ] at hd
  rw [div_eq_iff (by positivity)] at hd
  rw [gap_sum,card_univ,card_univ,hd,mul_div_cancel_left₀ _ h.pos.ne']
  ring

end LogRank.Correlation
