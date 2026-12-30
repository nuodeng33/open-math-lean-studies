module

public import LogRank.DoubleMarkSum
public import LogRank.DoubleMarkPrice

/-! Compare the maximum normalized energy with the observed square
and absorb all shared terms at its maximizing stage. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b : ℝ} {G H P B : Op Z d}

theorem caps_peak (v f : Coef Z d) (k N : ℕ) :
    ∃ X : ℝ, 0 ≤ X ∧ Caps v f k N X ∧
      ∃ j ≤ N, energy (rate d) (stage v j) f k d = amp j * X := by
  let W := fun j => energy (rate d) (stage v j) f k d / amp j
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range (N+1)) W (by simp)
  refine ⟨W j,div_nonneg (sqMean_nn _) (amp_pos _).le,?_,j,Nat.le_of_lt_succ
    (mem_range.mp hj),?_⟩
  · intro m hm
    rw [mul_comm,← div_le_iff₀ (amp_pos m)]
    exact hmax m (mem_range.mpr (Nat.lt_succ_of_le hm))
  unfold W
  rw [mul_div_cancel₀ _ (amp_pos j).ne']

theorem peak_estimate (hk : k+k = d) (hdeg : DegreeLE f k) (hv : central v)
    (he : 0 < η) (hn : energy (rate d) (1 : Op Z d) f k d ≤ amp N * η)
    (hw : ∀ j, sqMean d (output (rate d) (stage v j) f k) ≤ allowance d * (amp j * η))
    (hx : Caps v f k N X) (hX : 0 ≤ X) (j : ℕ) (hj : j ≤ N)
    (hj' : energy (rate d) (stage v j) f k d = amp j * X) :
    X ≤ 4 * allowance d * η := by
  have hb : 1 ≤ allowance d :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (fac_one _))
  rcases le_total X η with hs|hs
  · linarith only [hs,he,mul_le_mul_of_nonneg_right hb he.le]
  have hN := hn.trans (mul_le_mul_of_nonneg_left hs (amp_pos N).le)
  let F := coupon (rate d) 1 (stage v j) f k 0
  let G := output (rate d) (stage v j) f k
  let T := fun g => ∑ h ∈ range k, coupon (rate d) 1 (stage v j) f k (h+1) g
  have heq : F = G-T := by
    funext g
    rw [Pi.sub_apply,eq_sub_iff_add_eq]
    unfold F G T
    rw [coupon_sum _ _ (stage_probe v j).empty hdeg hk.le,sum_range_succ',add_comm]
  have hq : sqMean d F = amp j * X := by
    unfold F
    rw [coupon_base]
    exact hj'
  have hc : 4 * sqMean d T ≤ amp j * X := tail_sum hk hv hx hX hN j hj
  have hm : sqMean d G ≤ allowance d * (amp j * η) := hw _
  have hu : sqMean d F ≤ 2*(sqMean d G + sqMean d T) := heq ▸ sqMean_diff G T
  apply le_of_mul_le_mul_left _ (amp_pos j)
  linarith only [hu,hq,hc,hm]

theorem window (f : Coef Z d) (k : ℕ) (he : 0 < η) :
    ∃ N, 1 ≤ amp N * η ∧ energy (rate d) (1 : Op Z d) f k d ≤ amp N * η := by
  let E := energy (rate d) (1 : Op Z d) f k d
  have hE : 0 ≤ E := sqMean_nn _
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((1+E)/η) (by norm_num : (1:ℝ) < 4)
  have ha : 1+E ≤ amp N * η :=
    ((div_lt_iff₀ he).mp hN).le.trans (mul_le_mul_of_nonneg_right (wt_le_amp N) he.le)
  exact ⟨N,(le_add_of_nonneg_right hE).trans ha,(le_add_of_nonneg_left zero_le_one).trans ha⟩

end LogRank.Square.Fast.DoubleMark
