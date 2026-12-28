module

public import LogRank.FastInvPair

/-! Refitting on a long physical dictionary from a short range of measurements of all orders. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression
open scoped Classical

variable {X Z : Type} [Fintype Z] {d k : ℕ} {f : Key Z d → ℝ} {ε L : ℝ}

/-- The monitor uses the exact damped quadratic, including all long coefficients.
The ambient degree after refitting is twice the original physical cap. The
exponent in the price depends only on the monitored length k. -/
theorem refit_deep_fast (z : X → Z → ℝ) (x : X)
    (hk : 1 ≤ k) (hkd : 2*k ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (he : 0 < ε) (he' : ε ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (hs : ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2)
    (a : ℝ) (ha : |a| ≤ ε)
    (hw : let p := damp Z d L *ᵥ f
          MonitoredAll z x (concat p p + a • p) k ε) :
    ∃ g : Key Z (d+d) → ℝ,
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (R • (z i-z x)) ⬝ᵥ g =
        Jet.eval (z i-z x) ⬝ᵥ (damp Z d L *ᵥ f)) ∧
      en g ^ 2 ≤ (2 * (((2*k:ℕ):ℝ)+1))^(64*(2*k)) * ((d:ℝ)+1) * ε := by
  let p := damp Z d L *ᵥ f
  let r := fun _ : Z => R
  have hd : d ≤ d+d := by omega
  have hr : ScaleOK r (2*k) (d+d) ε := scale_constant R hR hs
  refine ⟨refit z x r p,(refit_empty hd z x hr.1 p).trans ((damp_empty L f).trans hz),
    fun i => ?_,?_⟩
  · rw [smul_sub]
    exact refit_eval hd z x i hr.1 p
  apply en_pairing_bound _ (refit_mem _ _ _ _) (by positivity)
  intro v hv hv'
  rw [refit_pair hd z x r p hv]
  exact Fast.pair_bound hd le_rfl hkd hk hf hz hl ht ha he he' hw
    (attenuate_space hr.1 z x hv) ((attenuate_en hr.1 v).trans hv')
    (attenuate_tail hr v hv')

end LogRank.Square
