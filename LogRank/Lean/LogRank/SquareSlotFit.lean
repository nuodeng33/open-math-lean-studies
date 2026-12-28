module

public import LogRank.SquareSlotLift

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {X Z : Type} [Fintype Z] {d D k : ℕ} {r : Z → ℝ}
    {f q : Key Z d → ℝ} {ε : ℝ}

theorem refit_size (z : X → Z → ℝ) (x : X) (hD : d+d ≤ D)
    (hd : 1 ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hk : DegreeLE f k) (hkd : 2*k ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : ScaleOK r d D ε) (hq : en (q-concat f f) ≤ ε^2)
    (hw : Monitored z x q k ε) :
    en (refit (D := D) z x r f)^2 ≤ 2^(10*d^3+30*d^2+10*d+27) * ε := by
  have h : d ≤ D := by omega
  apply en_pairing_bound _ (refit_mem _ _ _ _) (by positivity)
  intro v hv hv'
  rw [refit_pair h z x r f hv]
  exact inversion_actual h hD z x (attenuate_space hr.1 z x hv)
    ((attenuate_en hr.1 v).trans hv') hd hf hz hk hkd he he'
    (attenuate_tail hr v hv') hq hw

/-- A concrete low-energy polynomial on the rescaled points. Its evaluations
agree on all rows, including the anchor. -/
theorem refit_exists (z : X → Z → ℝ) (x : X) (hD : d+d ≤ D)
    (hd : 1 ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hk : DegreeLE f k) (hkd : 2*k ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : ScaleOK r d D ε) (hq : en (q-concat f f) ≤ ε^2)
    (hw : Monitored z x q k ε) :
    ∃ g : Key Z D → ℝ,
      g ∈ positive (inflate r z) x ∧ g (empty Z D) = 0 ∧
      (∀ i, Jet.eval (inflate r z i-inflate r z x) ⬝ᵥ g =
        Jet.eval (z i-z x) ⬝ᵥ f) ∧
      en g ^ 2 ≤ 2^(10*d^3+30*d^2+10*d+27) * ε := by
  have h : d ≤ D := by omega
  have hg := (refit_empty h z x hr.1 f).trans hz
  exact ⟨refit z x r f,(mem_positive _ _).mpr ⟨refit_mem _ _ _ _,hg⟩,
    hg,fun i => refit_eval h _ _ i hr.1 _,refit_size z x hD hd hf hz hk hkd he he' hr hq hw⟩

/-- Specialization to a quadratic identity with linear correction.
The physical word length cap is doubled and the alphabet is unchanged. -/
theorem refit_double (z : X → Z → ℝ) (x : X)
    (hd : 1 ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hk : DegreeLE f k) (hkd : 2*k ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (hs : ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(d+1))^2)
    (a : ℝ) (ha : |a| ≤ ε) (hw : Monitored z x (concat f f + a • f) k ε) :
    ∃ g : Key Z (d+d) → ℝ,
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (R • (z i-z x)) ⬝ᵥ g = Jet.eval (z i-z x) ⬝ᵥ f) ∧
      en g ^ 2 ≤ 2^(10*d^3+30*d^2+10*d+27) * ε := by
  obtain ⟨g,_,hg,hv,hl⟩ := refit_exists z x (le_refl (d+d)) hd hf hz hk hkd he he'
    (scale_constant R hR hs) (perturb_linear hf ha) hw
  refine ⟨g,hg,fun i => ?_,hl⟩
  rw [smul_sub]
  exact hv i

end LogRank.Square
