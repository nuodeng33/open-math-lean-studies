module

public import LogRank.KelvinTerminal
public import LogRank.KelvinThermo
public import LogRank.KelvinPicture
public import LogRank.KelvinExternal

/-! A cooled residual estimate at a nonterminal peak suffices for the full interval. -/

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

theorem Budget.bound {P O : ℝ → FieldOf I} {φ : ℝ → ℝ} {Q B : ℝ}
    (h : Budget M d r T β c ε) (hp : Free M d r T β c P)
    (hf : ∀ t, Within k (P t)) (hk : k+k ≤ d) (ho : ∀ t, Within d (O t))
    (hc : c ≤ 1/100) (hT : 0 ≤ T) (hφ : ContinuousOn φ (Icc 0 T))
    (hφ' : UpperSlope T φ) (hstop : O T = P T * P T)
    (hO : ∀ t ∈ Icc 0 T, discount φ t * sqMean d (O t) ≤ Q)
    (hR : ∀ t ∈ Ico 0 T,
      (∀ u ∈ Icc 0 T, discount φ u * fourth d β c P u ≤ discount φ t * fourth d β c P t) →
      discount φ t * sqMean d (warm β (-c) t (O t - P t * P t)) ≤
        B + discount φ t * fourth d β c P t / 6) :
    ∀ u ∈ Icc 0 T, discount φ u * fourth d β c P u ≤
      max (discount φ T * (exp (6*c*d) * sqMean d (O T))) (6 * (Q+B)) := by
  obtain ⟨t,ht,hm,he⟩ := h.choose hp hf hk ho hc hT hφ hφ' hstop
  intro u hu
  refine (hm u hu).trans ?_
  have hn : 0 ≤ discount φ t := (exp_pos _).le
  rcases he with ⟨rfl,ha⟩|⟨hlt,ha⟩
  · exact (mul_le_mul_of_nonneg_left ha hn).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  linarith only [mul_le_mul_of_nonneg_left ha hn,hO t ht,hR t ⟨ht.1,hlt⟩ hm]

end LogRank.Kelvin
