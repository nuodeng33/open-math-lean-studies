module

public import LogRank.DriftCutTarget
public import LogRank.DriftCutRestore
public import LogRank.FacetFlowExclude
public import LogRank.PrismSweep

/-! A simultaneous supported probe with no rank or width restriction on the prescribed targets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DriftCut

open Finset Real Matrix Jet Moment PrismSweep
open scoped Classical
variable {H I J L Z Y : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    {T : Finset Y} {K e q r r₀ d p t d₀ g : ℕ} {ω : ℝ}

theorem supported (A : Y → Matrix H I ℝ) (R : Y → Matrix H J ℝ)
    (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d₀ e g K)
    (h : Room K e q r d p t) (hω : 0 < ω) (hr : r₀ ≤ r)
    (hw : ((r₀:ℝ)/ω^2)^2 ≤ (r:ℝ))
    (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1) (hR : ∀ i, Angle.mass (R i) ≤ 1)
    (har : listRank (fun i => flat (A i)) ≤ r₀) :
    ∃ U ⊆ T, ∃ P : Matrix H H ℝ, U.Nonempty ∧ Angle.mass P ≤ 1 ∧
      (∀ i j, j ∉ cutSupport H (width r d t) → P i j = 0) ∧
      log ((T.card:ℝ) / U.card) ≤ fee K d t * log (2*(r:ℝ)+1) ∧
      ∀ (L Z : Type) [Fintype L] [Fintype Z],
      ∀ (Q : Matrix Z (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → Z → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q P w ≤ ((scale d t)^2)⁻¹) →
      U.card ≤ 4 * (U.filter (fun i => opLE (A i * Sᵀ) ((t^d:ℕ):ℝ)⁻¹ ∧
        opLE ((R i)ᵀ * (A i * Sᵀ)) (2/(K:ℝ)^1200+ω))).card := by
  obtain ⟨F,hf,hi,hc,hd,ht⟩ := projection A (sq_pos_of_pos hω) hA har
  have hm : F.rank^2 ≤ r := by
    have hh := (pow_le_pow_left₀ (by positivity) hd 2).trans hw
    exact_mod_cast hh
  obtain ⟨D,hD,hdr,heq⟩ := target R hf hi hc hR hm
  obtain ⟨U,hs,P,hu,hP,hzero,hcost,hprep⟩ :=
    PrismSweep.crossed_contraction_supported A D h (FacetFlow.exclude hK he hb)
      hT hA hD (har.trans hr) hdr
  refine ⟨U,hs,P,hu,hP,hzero,hcost,?_⟩
  intro L Z _ _ Q S hQ hS b hunit heq' htest
  refine (hprep L Z Q S hQ hS b hunit heq' htest).trans ?_
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro i hmem
  obtain ⟨hu',ho,hdir⟩ := PrismSweep.mem_both.mp hmem
  exact mem_filter.mpr ⟨hu',ho,restore hf (hR i) (heq i) (ht i) (by positivity) hω.le hS hdir⟩

end LogRank.DriftCut
