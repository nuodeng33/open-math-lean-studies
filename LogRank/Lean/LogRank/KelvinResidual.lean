module

public import LogRank.KelvinPair
public import LogRank.KelvinPeak

/-! At the selected peak the hot energy is paid by an observation and its cooled defect. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

open Set

theorem observe (hf : Within d F) (hg : Within d G) (a : I → ℝ)
    (h : (4/5:ℝ) * sqMean d (Celsius.heat c a F) ≤ sqMean d F) :
    sqMean d (Celsius.heat c a F) ≤
      3 * (sqMean d G + sqMean d (Celsius.heat (-c) a (G-F))) := by
  have he : sqMean d (Celsius.heat (-c) a (F-G)) = sqMean d (Celsius.heat (-c) a (G-F)) := by
    simp only [Celsius.heat,Celsius.tintField,sqMean,Pi.sub_apply,Complex.normSq_eq_norm_sq,
      norm_sub_rev (F _)]
  have hu := pair_small d (Celsius.heat c a F) (Celsius.heat (-c) a (F-G))
  rw [pair_cancel hf (hf.sub hg),bracket_sub_right,bracket_self,he] at hu
  have hn : 0 ≤ sqMean d (Celsius.heat c a F) := sqMean_nn _
  linarith only [hu,h,hn,pair_small d F G]

theorem Budget.peak_observation {P O : ℝ → FieldOf I} {φ : ℝ → ℝ}
    (h : Budget M d r T β c ε) (hp : Free M d r T β c P)
    (hf : ∀ t, Within k (P t)) (hk : k+k ≤ d) (ho : ∀ t, Within d (O t))
    (hc : c ≤ 1/100) (hT : 0 ≤ T) (hφ : ContinuousOn φ (Icc 0 T))
    (hφ' : UpperSlope T φ) :
    ∃ t ∈ Icc 0 T,
      (∀ u ∈ Icc 0 T, discount φ u * fourth d β c P u ≤ discount φ t * fourth d β c P t) ∧
      (t = T ∨ fourth d β c P t ≤
        3 * (sqMean d (O t) + sqMean d (warm β (-c) t (O t - P t * P t)))) := by
  obtain ⟨t,ht,hm,he⟩ := h.peak hp hf hk hT hφ hφ'
  refine ⟨t,ht,hm,he.imp_right fun hl => ?_⟩
  have hn : 0 ≤ fourth d β c P t := sqMean_nn _
  have hi : (4/5:ℝ) * fourth d β c P t ≤ sqMean d (P t*P t) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hc] : (4/5:ℝ) ≤ 1-20*c) hn).trans hl.2
  exact observe (c := c) (((hf t).mul (hf t)).mono hk) (ho t) (fun i => g (β i) t) hi

end LogRank.Kelvin
