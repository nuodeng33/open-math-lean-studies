module

public import StructureCompetition.SharedReadout.Universal

/-!
# Invariance under changing the orthonormal frame

Test against any continuous even function of the actual unit
direction. The resulting projective probability is independent of
the two-coordinate frame. See SHARED-READOUT.md §2, lines 64–70.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set Filter Topology MeasureTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (F G : SharedFamily E) {S : Space E}

lemma loss_neg (S : Space E) (x : E) : loss S (-x) = loss S x := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using loss_smul S (-1) x

theorem transport_center (hV : F.V = G.V) (hW : F.W = G.W) {s : ℝ}
    (hs : closest F.frame S s) :
    ∃ t, closest G.frame S t ∧
      (direction G.frame t = direction F.frame s ∨
       direction G.frame t = -direction F.frame s) := by
  have ha : direction F.frame s ∈ G.Vᗮ ⊓ G.W := by
    rw [←hV,←hW]
    exact direction_mem _ _
  obtain ⟨t,ht,he⟩ := projective_direction G.frame ha (direction_unit _ _)
  refine ⟨t,⟨ht,?_⟩,he⟩
  intro u _
  have hu : direction G.frame u ∈ F.Vᗮ ⊓ F.W := by
    rw [hV,hW]
    exact direction_mem _ _
  have h := closest_lower hs _ hu
  rw [direction_unit,mul_one] at h
  rcases he with he | he
  · exact he ▸ h
  · rw [he,loss_neg]
    exact h

theorem transport_density (hV : F.V = G.V) (hW : F.W = G.W) (hA : F.A = G.A)
    {s t : ℝ} (he : direction G.frame t = direction F.frame s ∨
      direction G.frame t = -direction F.frame s) :
    density F s = density G t := by
  have hk : incidentSpaces F s = incidentSpaces G t := by
    ext U
    rcases he with he | he <;> simp [incidentSpaces,hA,he]
  unfold density
  rw [hk]
  apply iInf_congr
  intro U
  rw [sigma,sigma,hV,hW]

private lemma direction_test {φ : E → ℝ} (hp : Continuous φ)
    {T : ∀ k : ℕ, Fin k → Space E} {c : ∀ k : ℕ, Fin k → ℝ}
    (hT : ∀ k i, T k i ∈ F.A)
    (hc : ∀ k i, closest F.frame (T k i) (c k i)) (ho : optimalRatio F T) :
    Tendsto (fun k => empirical (c k) (φ ∘ direction F.frame)) atTop
      (𝓝 (angularAverage F (φ ∘ direction F.frame))) := by
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn hp.continuousOn
  refine empirical_convergence_bounded F (fun k i => subset_grass _ (hT k i)) hc
    ((optimal_iff F).mp ho) (hp.comp (direction_continuous _)) ⟨B,?_⟩
  intro t
  rw [← Real.norm_eq_abs]
  exact hB _ (by rw [Metric.mem_sphere,dist_zero_right,direction_unit])

/-- The projective law is the same in either frame. Evenness is precisely
the compatibility condition for a test on unoriented unit vectors. -/
theorem frame_invariant (hV : F.V = G.V) (hW : F.W = G.W) (hA : F.A = G.A)
    {φ : E → ℝ} (hp : Continuous φ) (he : ∀ z, φ (-z) = φ z) :
    (∫ t, φ (direction F.frame t) ∂(angularProbability F : Measure ℝ)) =
      ∫ t, φ (direction G.frame t) ∂(angularProbability G : Measure ℝ) := by
  obtain ⟨T,hT,ho⟩ := actual_optimal_exists F
  choose c hc using fun k i => closest_exists F.frame (T k i)
  choose d hd hdir using fun k i => transport_center F G hV hW (hc k i)
  have ho' : optimalRatio G T := by
    unfold optimalRatio at ho ⊢
    rwa [←hW,←hA]
  have hT' : ∀ k i, T k i ∈ G.A := by rwa [←hA]
  rw [angular_integral,angular_integral]
  refine tendsto_nhds_unique (direction_test F hp hT hc ho)
    ((direction_test G hp hT' hd ho').congr ?_)
  intro k
  unfold empirical
  apply congrArg (fun x : ℝ => x / k)
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  rcases hdir k i with h | h
  · rw [h]
  · rw [h,he]

end
end StructureCompetition.SharedReadout
