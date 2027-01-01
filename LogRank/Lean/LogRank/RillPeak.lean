module

public import LogRank.RillBounds

/-! Comparing two maxima cancels the dependence of the conclusion on the rate.
The two weights differ by a factor proportional to the reciprocal gap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

open Set Real

theorem peak {δ : ℝ} (hδ : 0 < δ) (hd₀ : δ ≤ 1) {T Q : ℝ} {H Z h z p H' Z' : ℝ → ℝ} (hT : 0 ≤ T)
    (hH : ∀ t ∈ Icc 0 T, 0 ≤ H t) (hZ : ∀ t ∈ Icc 0 T, 0 ≤ Z t)
    (hh : ∀ t ∈ Icc 0 T, 0 ≤ h t) (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ p t) (hO : ∀ t ∈ Icc 0 T, q δ t * p t ≤ Q)
    (htZ : Z T = 0) (htH : H T = p T)
    (dH : ∀ t ∈ Icc 0 T, HasDerivAt H (H' t) t)
    (dZ : ∀ t ∈ Icc 0 T, HasDerivAt Z (Z' t) t)
    (rH : ∀ t ∈ Icc 0 T, h t - H t/1000000 ≤ H' t)
    (rZ : ∀ t ∈ Icc 0 T, z t + 2*Z t - δ^2*(z t+Z t+h t+H t)/2^120 ≤ Z' t)
    (rO : ∀ t ∈ Icc 0 T, H t ≤ √(H t*p t) + 1024*√(H t+h t)*√(Z t+z t)) :
    ∀ t ∈ Icc 0 T, q δ t * H t ≤ 4*Q := by
  have ht : T ∈ Icc 0 T := ⟨hT,le_refl _⟩
  have hQ : 0 ≤ Q := (mul_nonneg (q_pos δ T).le (hp T ht)).trans (hO _ ht)
  have choosePeak (L : ℝ) (hl : 2^48 ≤ δ*L) (hu : δ^2*L ≤ 2^100) :
      ∃ u ∈ Icc 0 T, q δ u * H u ≤ 2*Q ∧ q δ u * (δ*L * Z u) ≤ 2048*Q ∧
        ∀ t ∈ Icc 0 T, q δ t * (H t + L * Z t) ≤ q δ u * (H u + L * Z u) := by
    have hd (t) (ht : t ∈ Icc 0 T) :
        HasDerivAt (fun s => H s + L * Z s) (H' t + L * Z' t) t :=
      (dH t ht).fun_add ((dZ t ht).const_mul L)
    obtain ⟨u,hu',hm,hr⟩ := weighted_peak δ hT hd
    have he : H u ≤ 2*p u ∧ δ*L*Z u ≤ 2048*p u := by
      rcases hr with he|hr
      · rw [he,htH,htZ,mul_zero]
        constructor <;> linarith only [hp _ ht]
      exact peak_scalar hδ hd₀ hl hu (hH _ hu') (hZ _ hu') (hh _ hu') (hz _ hu')
        (hp _ hu') (rH _ hu') (rZ _ hu') (rO _ hu') hr
    refine ⟨u,hu',?_,?_,hm⟩
    · linarith only [mul_le_mul_of_nonneg_left he.1 (q_pos δ u).le,hO _ hu']
    linarith only [mul_le_mul_of_nonneg_left he.2 (q_pos δ u).le,hO _ hu']
  let A := 2^48 / δ
  let B := 2^100 / δ^2
  have eA : δ*A = 2^48 := by unfold A; field_simp
  have eB : δ^2*B = 2^100 := by unfold B; field_simp
  have e : δ*B = 2^52*A := by unfold A B; field_simp
  have la : δ^2*A ≤ 2^100 := by
    rw [sq,mul_assoc,eA]
    exact (mul_le_of_le_one_left (by positivity) hd₀).trans (by norm_num)
  have lb : 2^48 ≤ δ*B := by
    have : δ^2*B ≤ δ*B := by
      rw [sq,mul_assoc]
      exact mul_le_of_le_one_left (by unfold B; positivity) hd₀
    exact le_trans (by norm_num : (2:ℝ)^48 ≤ 2^100) (eB.symm.le.trans this)
  obtain ⟨u,hu,ha,_,hm⟩ := choosePeak A eA.ge la
  obtain ⟨w,_,hb,hc,hn⟩ := choosePeak B lb eB.le
  have he : q δ u * (A * Z u) ≤ Q := by
    have hw := mul_le_mul_of_nonneg_left (hn u hu) hδ.le
    have hd := (mul_le_mul_of_nonneg_left hb hδ.le).trans
      (mul_le_of_le_one_left (by positivity) hd₀)
    have hu' := mul_nonneg hδ.le (mul_nonneg (q_pos δ u).le (hH u hu))
    rw [show δ*(q δ u * (H u+B*Z u)) =
      δ*(q δ u*H u) + q δ u * (2^52*A*Z u) by rw [← e]; ring] at hw
    norm_num at hw
    linarith only [hw,hd,hc,hu',hQ]
  intro t ht
  have h₀ := mul_nonneg (q_pos δ t).le (hZ t ht)
  linarith only [hm t ht,ha,he,hQ,mul_nonneg (by unfold A; positivity : 0 ≤ A) h₀]

end LogRank.Square.Fast.Brook.Rill
