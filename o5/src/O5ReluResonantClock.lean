module

public import O5ReluResonantTrap

@[expose] public section

/-! The physical slow time for the actual O5 borderline branch tends to
infinity; the original squared radius has matching reciprocal bounds. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionSlowTime

namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem resonant_physical_clock (rate T : ℝ) (p v : ℝ → Params I G)
    (hRate : 0 < rate) (hp : ContinuousOn p (Ici T))
    (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hzero : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    let s t := normSq (p t)
    let A t := 4*(energyGap rate (p t)/s t+scaleDerivative rate (p t))
    ∃ a ≥ T, ∃ c > 0, ∃ C > 0,
      (∀ t ≥ a, c ≤ A t ∧ A t ≤ C) ∧
      Tendsto (slowClock s a) atTop atTop ∧ StrictMonoOn (slowClock s a) (Ici a) ∧
      ∀ b, a ≤ b → ((∫ t in a..b, A t) = (s b)⁻¹ - (s a)⁻¹) ∧
        ((s a)⁻¹ + C * (b-a))⁻¹ ≤ s b ∧ s b ≤ ((s a)⁻¹ + c * (b-a))⁻¹ ∧
        s a * Real.exp (-(C * slowClock s a b)) ≤ s b ∧
        s b ≤ s a * Real.exp (-(c * slowClock s a b)) := by
  dsimp only
  let s t := normSq (p t)
  let A t := 4*(energyGap rate (p t)/s t+scaleDerivative rate (p t))
  obtain ⟨a,ha,M,hM,c,hc,C,hC,hbounds⟩ :=
    resonant_ratio_bounded rate T p v hRate hp hpos hzero hq hvel hcl hFTC
  have hA (t : ℝ) (ht : a ≤ t) : 4*c ≤ A t ∧ A t ≤ 4*(M+C) := by
    obtain ⟨hQ₀,hQ,hj₀,hj⟩ := hbounds t ht
    dsimp [A,s]
    constructor <;> linarith only [hQ₀,hQ,hj₀,hj]
  have hDer : ∀ᵐ t : ℝ, a < t → HasDerivAt s (-(s t)^2*A t) t := by
    filter_upwards [ae_resonant_physical_radial_equations rate T p v hp hpos hvel hcl] with t ht hat
    have hS := hpos t (ha.trans hat.le)
    refine ((ht (ha.trans_lt hat)).1).congr_deriv ?_
    dsimp [s,A]
    field_simp [hS.ne']
  have hInt (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) :
      IntervalIntegrable (fun t => -(s t)^2*A t) volume x y ∧
      s y - s x = ∫ t in x..y, -(s t)^2 * A t := by
    obtain ⟨K,hK⟩ := squaredRadius_compact_lip rate T p v hp hvel hcl hFTC x y (ha.trans hax) hxy
    obtain ⟨hI,hF⟩ := integral_eq_sub_of_lipschitzOn hxy hK
      (hDer.mono fun t ht (hxy' : t ∈ Ioo x y) => ht (hax.trans_lt hxy'.1))
    exact ⟨hI,hF.symm⟩
  exact ⟨a,ha,4*c,by positivity,4*(M+C),by positivity,hA,
    slowClock_of_integral_radius (by positivity) (by positivity)
      (fun t ht => hpos t (ha.trans ht)) (.of_forall hA) hDer hInt⟩

#print axioms resonant_physical_clock
end
end MAIS.O5ExponentialAngular
