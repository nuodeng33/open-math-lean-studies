module

public import O5ReluNormalizedHybrid

@[expose] public section

/-! Install the abstract subtraction lemma in the actual ReLU parameter
equation with its own switching face labels and hybrid residual fan. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionUniformFace MAIS.SelectionFaceTaylor MAIS.SelectionNonzeroLimit MAIS.SelectionEnergy
open MAIS.O5Exponential
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I] {X : Type*}

def physicalIndex (p : Params I G) : FaceIndex I G := (maskAt p,tiedMask p)

theorem ae_physical_residual_equation (rate T last : ℝ) (p v y : ℝ → Params I G)
    (S : Finset X) (r : X → ℝ) (c : X → Params I G)
    (hrel : ∀ t, p t = modeSum S r c t + y t)
    (hr : ∀ i ∈ S, last ≤ r i)
    (hy : Tendsto (fun t => Real.exp (-last*t) • y t) atTop (𝓝 0))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hp : Tendsto p atTop (𝓝 0))
    (hprefix : ∀ᵐ t : ℝ, T < t → ∀ i ∈ S,
      physicalAmbientGenerator rate (physicalIndex (p t)) (parameterUnpack (c i)) =
        r i • parameterUnpack (c i)) :
    ∃ s : GateStatus I G, ∃ T' ≥ T, ∃ K ≥ 0, ∃ err : ℝ → ParameterSpace I G,
      (∀ t ≥ T', physicalIndex (p t) =
        (residualMask s (y t),residualTied s (y t))) ∧
      (∀ᵐ t : ℝ, T' < t →
        HasDerivAt (parameterUnpack ∘ y)
          (physicalAmbientGenerator rate (residualMask s (y t),residualTied s (y t))
             (parameterUnpack (y t)) + err t) t ∧
        ‖err t‖ ≤ K*‖parameterUnpack (p t)‖*‖centeredLogits (p t)‖) := by
  let A := physicalAmbientGenerator (I := I) (G := G) rate
  let f := physicalIndex ∘ p
  let u := parameterUnpack ∘ p
  let err := fun t => parameterUnpack (v t) - A (f t) (u t)
  obtain ⟨U,hU,K,hK,hUvel⟩ := ae_physical_path_packed rate T p v hvel hcl hp
  have hf : ∀ᵐ t : ℝ, U < t →
      HasDerivAt u (A (f t) (u t)+err t) t := hUvel.mono (fun t ht hT => (ht hT).1)
  have hpfx : ∀ᵐ t : ℝ, U < t → ∀ i ∈ S, A (f t) (parameterUnpack (c i)) =
      r i • parameterUnpack (c i) := hprefix.mono (fun _ ht hT => ht (hU.trans_lt hT))
  have hR := ae_subtract_invariant_prefix A f u err S r (fun i => parameterUnpack (c i)) U hf hpfx
  have hY : u - modeSum S r (fun i => parameterUnpack (c i)) = parameterUnpack ∘ y := by
    funext t
    change parameterUnpack (p t)-modeSum S r (fun i => parameterUnpack (c i)) t = parameterUnpack (y t)
    rw [hrel t,map_add,← modeSum_map]
    abel
  obtain ⟨s,hs⟩ := eventually_physical_faces_equal_residual_faces S r c y last hr hy
  obtain ⟨W,hW⟩ := eventually_atTop.mp hs
  let T' := max U W
  have hT' : T ≤ T' := hU.trans (le_max_left _ _)
  have hFace (t : ℝ) (ht : T' ≤ t) : physicalIndex (p t) =
      (residualMask s (y t),residualTied s (y t)) := by
    simpa only [physicalIndex,hrel t] using hW t ((le_max_right U W).trans ht)
  refine ⟨s,T',hT',K,hK,err,hFace,?_⟩
  filter_upwards [hUvel,hR] with t huv hr htT
  have hUt := (le_max_left U W).trans_lt htT
  have hder := hr hUt
  change HasDerivAt (u - modeSum S r (fun i => parameterUnpack (c i)))
    (A (f t) ((u - modeSum S r (fun i => parameterUnpack (c i))) t)+err t) t at hder
  rw [hY] at hder
  have hft : f t = (residualMask s (y t),residualTied s (y t)) := hFace t htT.le
  rw [hft] at hder
  exact ⟨hder,(huv hUt).2⟩

#print axioms ae_physical_residual_equation
end
end MAIS.O5ExponentialAngular
