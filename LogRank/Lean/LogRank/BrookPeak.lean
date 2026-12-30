module

public import LogRank.BrookPeakBounds

/-! Use two weighted maxima to bound both energies throughout the interval. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Set Real

theorem peak {T Q : ℝ} {H Z h z p H' Z' : ℝ → ℝ} (hT : 0 ≤ T)
    (hH : ∀ t ∈ Icc 0 T, 0 ≤ H t) (hZ : ∀ t ∈ Icc 0 T, 0 ≤ Z t)
    (hh : ∀ t ∈ Icc 0 T, 0 ≤ h t) (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ p t) (hO : ∀ t ∈ Icc 0 T, q t * p t ≤ Q)
    (htZ : Z T = 0) (htH : H T = p T)
    (dH : ∀ t ∈ Icc 0 T, HasDerivAt H (H' t) t)
    (dZ : ∀ t ∈ Icc 0 T, HasDerivAt Z (Z' t) t)
    (rH : ∀ t ∈ Icc 0 T, h t - H t/1000000 ≤ H' t)
    (rZ : ∀ t ∈ Icc 0 T, z t + 2*Z t - (z t+Z t+h t+H t)/2^120 ≤ Z' t)
    (rO : ∀ t ∈ Icc 0 T, H t ≤ √(H t*p t) + 1024*√(H t+h t)*√(Z t+z t)) :
    ∀ t ∈ Icc 0 T, q t * H t ≤ 4*Q := by
  have ht : T ∈ Icc 0 T := ⟨hT,le_refl _⟩
  have hQ : 0 ≤ Q := (mul_nonneg (q_pos T).le (hp T ht)).trans (hO _ ht)
  have choosePeak (L : ℝ) (hl : 2^48 ≤ L) (hu : L ≤ 2^100) :
      ∃ u ∈ Icc 0 T, q u * H u ≤ 2*Q ∧ q u * (L * Z u) ≤ 2048*Q ∧
        ∀ t ∈ Icc 0 T, q t * (H t + L * Z t) ≤ q u * (H u + L * Z u) := by
    have hd (t) (ht : t ∈ Icc 0 T) :
        HasDerivAt (fun s => H s + L * Z s) (H' t + L * Z' t) t :=
      (dH t ht).fun_add ((dZ t ht).const_mul L)
    obtain ⟨u,hu',hm,hr⟩ := weighted_peak hT hd
    have he : H u ≤ 2*p u ∧ L*Z u ≤ 2048*p u := by
      rcases hr with he|hr
      · rw [he,htH,htZ,mul_zero]
        constructor <;> linarith only [hp _ ht]
      exact peak_scalar hl hu (hH _ hu') (hZ _ hu') (hh _ hu') (hz _ hu')
        (hp _ hu') (rH _ hu') (rZ _ hu') (rO _ hu') hr
    refine ⟨u,hu',?_,?_,hm⟩
    · linarith only [mul_le_mul_of_nonneg_left he.1 (q_pos u).le,hO _ hu']
    linarith only [mul_le_mul_of_nonneg_left he.2 (q_pos u).le,hO _ hu']
  obtain ⟨u,hu,ha,_,hm⟩ := choosePeak (2^48) le_rfl (by norm_num)
  obtain ⟨w,_,hb,hc,hn⟩ := choosePeak (2^100) (by norm_num) le_rfl
  have hw := hn u hu
  have he : q u * (2^48 * Z u) ≤ Q := by
    norm_num at hc hw ⊢
    linarith only [hw,hb,hc,mul_nonneg (q_pos u).le (hH _ hu),hQ]
  intro t ht
  have hlt := hm t ht
  have h₀ := mul_nonneg (q_pos t).le (hZ _ ht)
  norm_num at hlt he
  linarith only [hlt,ha,he,hQ,h₀]

end LogRank.Square.Fast.Brook
