module

public import LogRank.DeficitDiagonal

/-! On retained rows a negative deficit is controlled by the
positive deficit on the complementary column set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {K p : ℕ} {e : ℝ}

theorem power_split {u v : ℝ} (h : -4 ≤ u+v) (p : ℕ) :
    |u|^p ≤ 8^p + 2^p*((max 0 u)^p + (max 0 v)^p) := by
  have hn : 0 ≤ max 0 v := le_max_left _ _
  have hu : 0 ≤ max 0 u := le_max_left _ _
  by_cases hb : |u| ≤ 8
  · exact (pow_le_pow_left₀ (abs_nonneg _) hb p).trans
      (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le (by positivity)
  rcases le_total 0 u with hi|hi
  · rw [abs_of_nonneg hi,max_eq_right hi]
    exact (le_add_of_nonneg_right (pow_nonneg hn _)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  rw [abs_of_nonpos hi] at hb ⊢
  have he : -u ≤ 2*max 0 v := by linarith [le_max_right (0:ℝ) v]
  apply (pow_le_pow_left₀ (neg_nonneg.mpr hi) he p).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hu _)) (by positivity)

theorem Calibrated.bound [Nonempty Y] (h : Calibrated f b K p e) (hp : 0 < p)
    {A : Finset X} (ha : Fintype.card X ≤ 2*A.card)
    (hg : ∀ x ∈ A, -4 ≤ gap f b K e univ x) (T : Finset Y) :
    (∑ x ∈ A, |gap f b K e T x|^p) ≤ A.card*(32:ℝ)^p := by
  classical
  let z := gap f b K e
  have hm (U : Finset Y) :
      (∑ x ∈ A, max 0 (z U x)^p) ≤ 4*(A.card:ℝ) := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun _ _ _ => pow_nonneg (le_max_left _ _) _)).trans
    apply (h.moment hp le_rfl U).trans
    linarith only [(show (Fintype.card X:ℝ) ≤ 2*A.card by exact_mod_cast ha)]
  apply (sum_le_sum (s := A) fun x hx => power_split
    (u := z T x) (v := z (univ \ T) x) (by unfold z; rw [gap_add]; exact hg _ hx) p).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib]
  have hb : 8*(2:ℝ)^p ≤ 16^p := by
    rw [show (16:ℝ) = 8*2 by norm_num,mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hp.ne') (by positivity)
  have hc : (2:ℝ)*16^p ≤ 32^p := by
    rw [show (32:ℝ) = 2*16 by norm_num,mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hp.ne') (by positivity)
  have he : (8:ℝ)^p ≤ 16^p := by gcongr; norm_num
  have hn := Nat.cast_nonneg (α := ℝ) A.card
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (hm T) (hm (univ \ T)))
    (show 0 ≤ (2:ℝ)^p by positivity),mul_le_mul_of_nonneg_left hb hn,
    mul_le_mul_of_nonneg_left hc hn,mul_le_mul_of_nonneg_left he hn]

end LogRank.Correlation
