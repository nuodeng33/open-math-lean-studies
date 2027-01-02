module

public import LogRank.KelvinMax
public import LogRank.KelvinCool

/-! A single heated peak supplies a large cold square unless the peak is terminal. -/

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
variable {P : ℝ → FieldOf I} {φ : ℝ → ℝ}

theorem Budget.at_peak (h : Budget M d r T β c ε) (hp : Free M d r T β c P)
    (hf : Within k (P t)) (hk : k+k ≤ d) (ht : 0 ≤ t) (hlt : t < T)
    (hφ : UpperSlope T φ)
    (hm : ∀ u ∈ Icc 0 T,
      discount φ u * fourth d β c P u ≤ discount φ t * fourth d β c P t) :
    fourthLoad d β c P t ≤ 10 * fourth d β c P t ∧
    (1-20*c) * fourth d β c P t ≤ sqMean d (P t * P t) := by
  obtain ⟨y,hy,he⟩ := h.fourth_slope hp ⟨ht,hlt.le⟩ hf hk
  have hn : 0 ≤ fourth d β c P t := sqMean_nn _
  have hd := peak_deriv ht hlt hy hn hφ hm
  have hl : fourthLoad d β c P t ≤ 10 * fourth d β c P t := by
    linarith only [he,hd,mul_le_mul_of_nonneg_right h.small hn]
  exact ⟨hl,cold_peak hf hk h.heat_nn hl⟩

theorem Budget.peak (h : Budget M d r T β c ε) (hp : Free M d r T β c P)
    (hf : ∀ t, Within k (P t)) (hk : k+k ≤ d)
    (hT : 0 ≤ T) (hφ : ContinuousOn φ (Icc 0 T)) (hφ' : UpperSlope T φ) :
    ∃ t ∈ Icc 0 T,
      (∀ u ∈ Icc 0 T, discount φ u * fourth d β c P u ≤ discount φ t * fourth d β c P t) ∧
      (t = T ∨ (fourthLoad d β c P t ≤ 10 * fourth d β c P t ∧
        (1-20*c) * fourth d β c P t ≤ sqMean d (P t * P t))) := by
  have hd (u) (_ : u ∈ Icc 0 T) : DifferentiableAt ℝ (fourth d β c P) u :=
    ((hp u).square_slope d).differentiableAt
  obtain ⟨u,hu,hm⟩ := select_peak hT hφ hd
  refine ⟨u,hu,hm,?_⟩
  rcases hu.2.eq_or_lt with hu' | hu'
  · exact Or.inl hu'
  exact Or.inr (h.at_peak hp (hf u) hk hu.1 hu' hφ' hm)

end LogRank.Kelvin
