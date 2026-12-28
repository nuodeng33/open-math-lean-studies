module

public import LogRank.FastInvWindow
public import LogRank.FastInvTail

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k N : ℕ} {f v : Coef Z d} {X η : ℝ}

theorem caps_peak (v f : Coef Z d) (k N : ℕ) :
    ∃ X : ℝ, 0 ≤ X ∧ Caps v f k N X ∧
      ∃ j ≤ N, energy (speed d) (stage v j) f k d = amp j * X := by
  let W := fun j => energy (speed d) (stage v j) f k d / amp j
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range (N+1)) W (by simp)
  refine ⟨W j,div_nonneg (sqMean_nn _) (amp_pos _).le,?_,j,Nat.le_of_lt_succ
    (mem_range.mp hj),?_⟩
  · intro m hm
    rw [mul_comm,← div_le_iff₀ (amp_pos m)]
    exact hmax m (mem_range.mpr (Nat.lt_succ_of_le hm))
  unfold W
  rw [mul_div_cancel₀ _ (amp_pos j).ne']

theorem tail_sum (hd : 1 ≤ d) (hk : k+k = d)
    (hf : en f ≤ 1) (hv : central v) (hx : Caps v f k N X)
    (hX : 0 ≤ X) (hN : budget d ≤ amp N * X) (j : ℕ) (hj : j ≤ N) :
    4 * sqMean d (fun g =>
      ∑ h ∈ range k, coupon (speed d) 1 (stage v j) f k (h+1) g) ≤ amp j * X := by
  let F := fun h => coupon (speed d) 1 (stage v j) f k (h+1)
  have hr := reserve_pos d
  have he (h : ℕ) (hh : h ∈ range k) : sqMean d (F h) ≤ 130 * amp j * X / reserve d := by
    rw [le_div_iff₀ hr,mul_comm]
    exact coupon_tail (by omega) (mem_range.mp hh) hk hf hv hx hX hN j hj
  have ht := sqMean_list (range k) F he
  rw [card_range] at ht
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hr]
  exact (show _ = (520 * (k:ℝ)^2) * (amp j * X) by ring).trans_le
    ((mul_le_mul_of_nonneg_right (reserve_room hd (by omega : k ≤ d))
      (mul_nonneg (amp_pos _).le hX)).trans_eq (mul_comm _ _))

theorem peak_estimate (hd : 1 ≤ d) (hk : k+k = d) (hdeg : DegreeLE f k)
    (hf : en f ≤ 1) (hv : central v) (_he : 0 < η)
    (hn : 1 ≤ amp N * η) (hw : WindowAll f v k N η)
    (hx : Caps v f k N X) (hX : 0 ≤ X) (j : ℕ) (hj : j ≤ N)
    (hj' : energy (speed d) (stage v j) f k d = amp j * X) :
    X ≤ 4 * budget d * η := by
  have hb := zero_le_one.trans (budget_ge d)
  rcases le_total X (budget d * η) with hs|hs
  · linarith only [hs,hX]
  have hN : budget d ≤ amp N * X := by
    refine (le_mul_of_one_le_right hb hn).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs (amp_pos _).le
  let F := coupon (speed d) 1 (stage v j) f k 0
  let G := output (speed d) (stage v j) f k
  let T := fun g => ∑ h ∈ range k, coupon (speed d) 1 (stage v j) f k (h+1) g
  have heq : F = G-T := by
    funext g
    rw [Pi.sub_apply,eq_sub_iff_add_eq]
    unfold F G T
    rw [coupon_sum _ _ (stage_probe v j).empty hdeg hk.le,sum_range_succ',add_comm]
  have hq : sqMean d F = amp j * X := by
    unfold F
    rw [coupon_base]
    exact hj'
  have hc : 4 * sqMean d T ≤ amp j * X := tail_sum hd hk hf hv hx hX hN j hj
  have hm : sqMean d G ≤ budget d * (amp j * η) := hw _ hj
  have hu : sqMean d F ≤ 2*(sqMean d G + sqMean d T) := heq ▸ sqMean_diff G T
  apply le_of_mul_le_mul_left _ (amp_pos j)
  linarith only [hu,hq,hc,hm]

theorem control (hd : 1 ≤ d) (hk : k+k = d) (hdeg : DegreeLE f k)
    (hf : en f ≤ 1) (hv : central v) (he : 0 < η)
    (hn : 1 ≤ amp N * η) (hw : WindowAll f v k N η) :
    ∃ Y : ℝ, 0 ≤ Y ∧ controlled v f N Y ∧ Y^2 ≤ 4 * budget d * η := by
  obtain ⟨X,hX,hx,j,hj,hp⟩ := caps_peak v f k N
  refine ⟨Real.sqrt X,Real.sqrt_nonneg _,?_,?_⟩
  · intro s _ m hm
    by_cases hs : s ≤ k
    · apply (sq_le_sq₀ (en_nn _) (mul_nonneg (wt_pos m).le (Real.sqrt_nonneg _))).mp
      rw [mul_pow,Real.sq_sqrt hX]
      exact (energy_ge hs (by omega) _ _).trans (hx m hm)
    rw [read_degree _ (stage_probe _ _).empty f
      (fun _ h => hdeg _ ((lt_of_not_ge hs).trans_le h)),en,zero_dotProduct]
    exact mul_nonneg (wt_pos m).le (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hX]
  exact peak_estimate hd hk hdeg hf hv he hn hw hx hX j hj hp

end LogRank.Square.Fast
