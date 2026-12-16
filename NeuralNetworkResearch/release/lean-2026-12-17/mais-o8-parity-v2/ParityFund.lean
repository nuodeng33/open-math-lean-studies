import ParityLift
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

def meter (Y : ℕ → State) (n : ℕ) := ∑ i ∈ range n, R (Y i)
def spent (η : ℝ) (Y : ℕ → State) (n : ℕ) := ∑ i ∈ range n, (τ η (Y i))^2

theorem meter_inc (Y : ℕ → State) (n : ℕ) : meter Y (n+1)-meter Y n = R (Y n) := by
  rw [meter,meter,sum_range_succ,add_sub_cancel_left]
theorem spent_inc (η : ℝ) (Y : ℕ → State) (n : ℕ) :
    spent η Y (n+1)-spent η Y n = τ η (Y n)^2 := by
  rw [spent,spent,sum_range_succ,add_sub_cancel_left]

theorem spent_mono (η : ℝ) (Y : ℕ → State) : Monotone (spent η Y) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (by rw [spent_inc];positivity)

def LowRun (M₀ : ℝ) (Y : ℕ → State) (l r : ℕ) := ∀ k, l ≤ k → k ≤ r → |a (Y k)| < M₀

structure LowBudget (M₀ H T η : ℝ) (Y : ℕ → State) (V : ℕ → ℝ) : Prop where
  Tpos : 0 < T
  Hpos : 0 < H
  Hsmall : H*η ≤ 1/64
  tick : 3000001*η^2 ≤ 1/64
  lo : ∀ n, |a (Y n)| < M₀ → imbalance (Y n)-M₀^2/64 ≤ V n
  hi : ∀ n, |a (Y n)| < M₀ → V n ≤ liftI H η (Y n)
  short : ∀ l r, l ≤ r → LowRun M₀ Y l r → meter Y r-meter Y l < T →
    V r+spent η Y r ≤ V l+spent η Y l+M₀^2/8
  long : ∀ l r, l ≤ r → LowRun M₀ Y l r →
    T ≤ meter Y r-meter Y l → meter Y r-meter Y l ≤ T+1 →
    V r+spent η Y r ≤ V l+spent η Y l

def splice (M₀ H η : ℝ) (Y : ℕ → State) (V : ℕ → ℝ) (n : ℕ) :=
  (if |a (Y n)| < M₀ then V n else liftI H η (Y n)) + spent η Y n

variable {C ρ δ M₀ H η s T : ℝ} {Y : ℕ → State} {V : ℕ → ℝ} {l : ℕ}

theorem flip_cost (he : 0 < η) (hy : motion η Y) (ha : a (Y l) ≠ 0)
    (hf : 0 < a (Y (l+1)) ↔ ¬0 < a (Y l)) : unitFee ≤ R (Y l) := by
  obtain ⟨s,hs⟩ := pick_sign (Y l)
  apply wrong_mass hs
  intro hc
  have h0 := wrong_upper le_rfl hc
  have h1 : 0 < P (-s) (Y l) := by
    have hk := signed_change hy hs.1 l
    have hh : s*a (Y (l+1)) < s*a (Y l) := by
      by_cases h : 0 < a (Y l)
      · have h' := le_of_not_gt (mt hf.mp (not_not.mpr h))
        have hz := hs.read
        rw [abs_of_pos h] at hz
        rcases hs.1 with e|e <;> rw [e] at hz ⊢ <;> linarith
      · have h' := hf.mpr h
        rcases hs.1 with e|e
        · have hz := hs.read
          rw [e,abs_of_nonpos (le_of_not_gt h)] at hz
          exact False.elim (ha (by linarith))
        · rw [e];linarith
    have hv : P s (Y l) - P (-s) (Y l) < 0 :=
      neg_of_mul_neg_right (show η*(P s (Y l)-P (-s) (Y l)) < 0 by linarith) he.le
    linarith [P_nn s (Y l)]
  linarith

theorem meter_cross (he : 0 < η) (hy : motion η Y) (ha : ∀ n, a (Y n) ≠ 0)
    (hr : Reverses Y) (l : ℕ) (T : ℝ) : ∃ j, l ≤ j ∧ T ≤ meter Y j - meter Y l := by
  have h (n : ℕ) : ∃ j, l ≤ j ∧ n*unitFee ≤ meter Y j - meter Y l := by
    induction n with
    | zero => exact ⟨l,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨j,hj,hq⟩ := ih
      obtain ⟨k,hk,hf⟩ := hr j
      have hm : Monotone (meter Y) := monotone_nat_of_le_succ fun k =>
        sub_nonneg.mp (by rw [meter_inc]; exact R_nn _)
      refine ⟨k+1,(hj.trans hk).trans (Nat.le_succ _),?_⟩
      rw [Nat.cast_succ]
      linarith [hm hk, meter_inc Y k, flip_cost he hy (ha k) hf]
  obtain ⟨n,hn⟩ := exists_nat_gt (T/unitFee)
  obtain ⟨j,hj,hb⟩ := h n
  exact ⟨j,hj,le_trans ((div_lt_iff₀ fee_pos).mp hn).le hb⟩

theorem splice_high (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (hr : Reverses Y) (hm : M₀ ≤ |a (Y l)|)
    (b : LowBudget M₀ H T η Y V) (hlarge : 3000001 ≤ H*ρ*unitFee) :
    splice M₀ H η Y V (l+1) ≤ splice M₀ H η Y V l := by
  have h0 := high_lift h he ht hy hr hm b.Hpos hlarge (by linarith [b.Hsmall])
  have h1 := pow_le_pow_left₀ (τ_nn he (Y l)) (τ_le he le_rfl) 2
  rw [mul_pow,sq_abs] at h1
  rw [splice,splice,if_neg hm.not_gt]
  split
  · next hh => linarith [b.hi _ hh,spent_inc η Y l,sq_nonneg (η*G (Y l))]
  · linarith [spent_inc η Y l,sq_nonneg (η*G (Y l))]

theorem splice_enter (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (hr : Reverses Y) (hl : |a (Y l)| < M₀)
    (hm : M₀ ≤ |a (Y (l+1))|) (b : LowBudget M₀ H T η Y V) :
    splice M₀ H η Y V (l+1) + M₀^2/8 ≤ V l+spent η Y l := by
  have hj := pow_le_pow_left₀ (half_pos (lt_of_lt_of_le
    (show 0 < M₀ by linarith [h.base]) hm)).le (entrance_cost h he ht hy hr hl hm) 2
  rw [div_pow,sq_abs,sq_abs] at hj
  have hi := imbalance_residual he (Y l)
  have hh : η*G (Y l) = a (Y (l+1))-a (Y l) := by rw [hy l,G_step,add_sub_cancel_left]
  rw [hh,←hy l] at hi
  have hv := pow_le_pow_left₀ (τ_nn he (Y l)) (τ_le he hl.le) 2
  rw [mul_pow] at hv
  have hs := pow_le_pow_left₀ (show 0 ≤ M₀ by linarith [h.base]) hm 2
  rw [sq_abs] at hs
  rw [splice,if_neg hm.not_gt,liftI]
  linarith only [hj,hi,b.lo l hl,hv,hs,mul_le_mul_of_nonneg_right b.tick (sq_nonneg M₀),
    mul_le_mul_of_nonneg_right b.Hsmall (sq_nonneg (a (Y (l+1)))),spent_inc η Y l,sq_nonneg M₀]

end MAIS.CoinLine.Parity
