module

public import O5ExponentialFanRegularity

@[expose] public section

/-! Exact finite-fan leading mode under the physical path's ordinary
compact-interval Lipschitz regularity and continuous quadratic potential.
No separate regularity assumption on logarithmic amplitude, normalized
angle, corrected energy, or path length. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype F]
  [FiniteDimensional ℝ E] [CompleteSpace E]

theorem finite_face_exponential_mode_of_compact_lipschitz (A : F → E →L[ℝ] E)
    (hA : ∀ i, (A i).toLinearMap.IsSymmetric)
    (face : ℝ → F) (u e : ℝ → E) (energy : ℝ → ℝ) (T b K : ℝ)
    (hb : 0 < b) (hK : 0 ≤ K)
    (hnz : ∀ t ≥ T, u t ≠ 0)
    (hU : ∀ a c, T ≤ a → a ≤ c → ∃ C : ℝ≥0, LipschitzOnWith C u (Icc a c))
    (hE : ContinuousOn energy (Ici T))
    (hsel : ∀ t ≥ T, energy t = ray (A (face t)) (unit (u t))/2)
    (hder : ∀ᵐ t : ℝ, T < t →
        HasDerivAt u (A (face t) (u t)+e t) t ∧ ‖e t‖ ≤ K*Real.exp (-b*t)*‖u t‖) :
    ∃ dStar : ℝ, ∃ w : E, w ≠ 0 ∧
        Tendsto (fun t => Real.exp (-dStar*t) • u t) atTop (𝓝 w) := by
  let M := (1 + (2*K)^2/2)/(2*b)
  have hM0 : 0 ≤ M := by positivity
  have hM : 1 ≤ 2*M*b-(2*K)^2/2 := by
    have hbe : 2*b ≠ 0 := by positivity
    unfold M
    apply le_of_eq
    field_simp [hbe]
    <;> ring
  have hLip (a c : ℝ) (ha : T ≤ a) (hac : a ≤ c) :
      ∃ L R : ℝ≥0, LipschitzOnWith L (fun t => unit (u t)) (Icc a c) ∧
        LipschitzOnWith R (fun t => Real.log ‖u t‖) (Icc a c) := by
    obtain ⟨C,hC⟩ := hU a c ha hac
    exact lipschitz_unit_and_log_on_compact hac hC (fun t ht => hnz t (ha.trans ht.1))
  have hCorr (a c : ℝ) (ha : T ≤ a) (hac : a ≤ c) :
      ∃ L : ℝ≥0, LipschitzOnWith L (rayEnergy energy b M) (Icc a c) := by
    obtain ⟨L,R,hXL,hXR⟩ := hLip a c ha hac
    obtain ⟨E₀,hE₀⟩ := finite_selected_energy_lipschitz A face (fun t => unit (u t)) energy hac hXL
      (fun t ht => norm_unit (hnz t (ha.trans ht.1)))
      (hE.mono (fun _ h => ha.trans h.1)) (fun t ht => hsel t (ha.trans ht.1))
    obtain ⟨E₁,hE₁⟩ := expCorrection_lipschitz_on_Icc a c b M hb hM0
    exact ⟨E₀+E₁,hE₀.neg.add hE₁⟩
  exact finite_face_exponential_mode A hA face u e energy T b M K hb hM0 hK hnz hE
    (locallyLipschitz_tail_from_compact (fun c hc => hCorr T c le_rfl hc))
    hCorr (fun a c ha hac => by obtain ⟨_, R, _, hR⟩ := hLip a c ha hac; exact ⟨R,hR⟩)
    (fun a c ha hac => by obtain ⟨L, _, hL, _⟩ := hLip a c ha hac; exact ⟨L,hL⟩)
    hsel hM hder

#print axioms finite_face_exponential_mode_of_compact_lipschitz
end
end MAIS.O5ExponentialAngular
