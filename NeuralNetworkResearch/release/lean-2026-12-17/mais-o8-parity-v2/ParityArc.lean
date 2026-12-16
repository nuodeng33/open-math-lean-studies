import ParityUniform

/-! §4. Every step in the original scalar window, not just the tail.
   The two interlaced contractions combine into a one-step telescoping bill. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Real Filter
open scoped Topology
variable {η : ℝ} {Y : ℕ → State} {U : Hidden}

def arc (η : ℝ) (U : Hidden) :=
  1/(256*(L:ℝ)^2) ≤ limitQ η U-1 ∧ limitQ η U-1 ≤ 1-3/(10*12*(L:ℝ))

def narrow (η : ℝ) (Y : ℕ → State) :=
  ∀ n, 1+η/2 < curvature η (Y n) ∧ curvature η (Y n) ≤ 2-2/10^9

def pair_ampl (Y : ℕ → State) (n : ℕ) := |a (Y n)| + |a (Y (n+1))|

theorem arc_control (he' : η ≤ ηA) (hw : arc η U)
    (hc : ∀ n, |curvature η (Y n)-limitQ η U| < 1/10^9) :
    narrow η Y := by
  intro n
  unfold arc L at hw
  unfold ηA at he'
  norm_num at he' hw
  constructor <;> linarith [(abs_lt.mp (hc n)).1,(abs_lt.mp (hc n)).2]

open private persist from ParityWindow in
theorem every_of_arc (he : 0 < η) (he' : η ≤ ηA) (hy : ToEnd η Y U)
    (hw : narrow η Y) : EveryFlip Y := by
  intro n
  by_contra h
  have h0 : 0 < a (Y (n+1)) ↔ 0 < a (Y n) := by tauto
  have hi (m : ℕ) (hm : n ≤ m) : 0 < a (Y (m+1)) ↔ 0 < a (Y m) := by
    induction m,hm using Nat.le_induction with
    | base => exact h0
    | succ m hm ih =>
      exact persist (two_step he he' hy.1 m) (by linarith [(hw (m+1)).2])
        (by linarith [(hw m).1]) (hy.2.1 m) ih
  obtain ⟨m,hm,hf⟩ := hy.2.2.1 n
  have ht := hi m hm
  tauto

private theorem interlaced {x y z p q η : ℝ} (h : |z - (p*y+q*x)| ≤ η * (|x|/2))
    (hp : 0 ≤ p) (hq : q ≤ 1-2/10^9) (ht : η ≤ 1/10^9) (hx : x ≠ 0)
    (hy : 0 < y ↔ ¬ 0 < x) (hz : 0 < z ↔ ¬ 0 < y) :
    |z| ≤ (1-1/10^9)*|x| := by
  rw [abs_le] at h
  rcases lt_or_gt_of_ne hx with h0|h0
  · have h1 := hy.mpr h0.not_gt
    have h2 := le_of_not_gt (show ¬0 < z by tauto)
    rw [abs_of_neg h0] at h ⊢
    rw [abs_of_nonpos h2]
    linarith [mul_le_mul_of_nonpos_right hq h0.le,mul_le_mul_of_nonpos_right ht h0.le,mul_nonneg hp h1.le]
  · have h1 := le_of_not_gt (show ¬0 < y by tauto)
    have h2 := hz.mpr h1.not_gt
    rw [abs_of_pos h0] at h ⊢
    rw [abs_of_pos h2]
    linarith [mul_le_mul_of_nonneg_right hq h0.le,mul_le_mul_of_nonneg_right ht h0.le,
      mul_nonpos_of_nonneg_of_nonpos hp h1]

theorem contracting (he : 0 < η) (he' : η ≤ ηA) (hy : ToEnd η Y U)
    (hw : narrow η Y) (n : ℕ) :
    |a (Y (n+2))| ≤ (1-1/10^9)*|a (Y n)| := by
  have hf := every_of_arc he he' hy hw
  exact interlaced (two_step he he' hy.1 n) (by linarith [(hw (n+1)).2])
    (by linarith [(hw n).2]) (he'.trans (by norm_num [ηA])) (hy.2.1 n) (hf n) (hf (n+1))

theorem short_clock (he : 0 < η) (he' : η ≤ ηA) (hy : ToEnd η Y U)
    (hw : narrow η Y) {n m : ℕ} (hn : n ≤ m) :
    clock η Y m - clock η Y n ≤ η * (10^9*pair_ampl Y n) := by
  suffices h : clock η Y m + η*(10^9*pair_ampl Y m) ≤ clock η Y n + η*(10^9*pair_ampl Y n) by
    linarith [show 0 ≤ η*(10^9*pair_ampl Y m) by unfold pair_ampl; positivity]
  induction m,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hc : |a (Y m)|+10^9*pair_ampl Y (m+1) ≤ 10^9*pair_ampl Y m := by
      unfold pair_ampl; linarith [contracting he he' hy hw m]
    linarith [mul_le_mul_of_nonneg_left hc he.le,tick η Y m]

end MAIS.CoinLine.Parity
