import ParityFast
import ParityUpper

/-! Exact reduction of the two limits to a lower endpoint estimate and
    a fast-tail null set. No upper endpoint input. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real MeasureTheory
open scoped Topology

def LowerInput (η θ : ℝ) := ∀ᵐ S : State ∂volume,
  let Y := fun n => Z η n S
  Reverses Y → Tendsto (fun n => a (Y n)) atTop (𝓝 0) ∧
    ∃ U, Tendsto (fun n => u (Y n)) atTop (𝓝 U) ∧ 1-θ/8 < limitQ η U

def FastInput (η θ : ℝ) := ∀ᵐ S : State ∂volume, ¬ Fast θ (fun n => Z η n S)

theorem sign_of_endpoint {η θ : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    (hb : η < θ/4) (ht : θ ≤ 1/2) (hl : LowerInput η θ) (hf : FastInput η θ) :
    SignInput η := by
  filter_upwards [clean_readouts η,hl,hf] with S ha hl hf
  intro hr
  obtain ⟨hz,U,hu,hq⟩ := hl hr
  have hi := physical_motion η S
  apply alternates_of_limit he he' hi ha hr hz hu _ (curvature_upper he hi ha hz hu)
  by_contra! h
  exact hf (fast_of_limit he he' hb.le ht hi ha hr hz hu (abs_lt.mpr ⟨by linarith,by linarith⟩))

theorem limits_of_endpoint_bound {η θ : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    (hb : η < θ/4) (ht : θ ≤ 1/2) (hl : LowerInput η θ) (hf : FastInput η θ)
    {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun k => q η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
    Tendsto (fun k => q η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1)) :=
  limits_of_sign he he' (sign_of_endpoint he he' hb ht hl hf) hσ

end MAIS.CoinLine.Parity
