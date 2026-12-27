import BCWire.Main
import Ch4.Dense

/-! Connect the original three-chart game, in its original order, to
exact-degree readouts and the actual union of limiting spaces. -/
namespace MultiplicationBudget.JointDensity
open Set Metric BCScalar DropUnion
noncomputable section

theorem original_targets : closure exactOutputs = closure BCWire.unionImage := by
  have h : allWeights = BCWire.unionImage := union_assoc _ _ _
  rw [exact_closure,←weights_closure,h]

theorem original_game (y : Coefficients) :
    infDist y (closure exactOutputs) = BCWire.game y := by
  rw [original_targets,BCWire.competition]

theorem original_maximum :
    ∃ y ∈ shell, (∀ x ∈ shell, BCWire.game x ≤ BCWire.game y) ∧
      worst (closure exactOutputs) = BCWire.game y ∧
      (Dense BCWire.unionImage ↔ dSix = 32) ∧
      (BCWire.game y = 0 ↔ ∀ x : E32, ∃ P ∈ OmegaUnion, matVec33 P x = x) := by
  obtain ⟨y,hy,hmax,_,he⟩ := BCWire.sphere_maximum
  have hw : worst (closure exactOutputs) = BCWire.game y := by
    refine le_antisymm (worst_le _ _ ?_) ?_
    · intro x hx
      rw [original_game]
      exact hmax x hx
    rw [←original_game]
    exact le_worst _ y hy
  have hg : BCWire.game y = 0 ↔ dSix = 32 := by rw [←hw,dSix_iff_zero]
  exact ⟨y,hy,hmax,hw,he.trans hg,
    hg.trans (fullCoverage_iff_degree.symm.trans fullCoverage_iff_all_planes)⟩

theorem original_coverage_iff :
    (∀ y : Coefficients, BCWire.game y = 0) ↔ FullCoverage := by
  obtain ⟨_,_,_,_,he,_⟩ := original_maximum
  exact BCWire.dense_iff.symm.trans (he.trans fullCoverage_iff_degree.symm)

/-- The nearest points to a target in the original closed game are precisely
its projections onto maximizing planes. Ties between planes are allowed. -/
theorem original_best_projection (x y : E32) :
    (encode y ∈ closure BCWire.unionImage ∧
      dist (encode x) (encode y) = BCWire.game (encode x)) ↔
      ∃ P ∈ OmegaUnion, matVec33 P x = y ∧
        ∀ Q ∈ OmegaUnion, normSq33 (matVec33 Q x) ≤ normSq33 (matVec33 P x) := by
  rw [← original_targets,← original_game]
  obtain ⟨Q,hQ,hmax,he⟩ := published_prop46 x
  constructor
  · rintro ⟨hy,hd⟩
    rw [actual_wireUnion_closed_eq] at hy
    obtain ⟨z,⟨P,hP,hfix⟩,hyz⟩ := hy
    have hz := encode.injective hyz
    subst z
    have hp := OmegaUnion_subset_Gr8 hP
    have hs : dist (encode x) (encode y) ^ 2 =
        infDist (encode x) (closure exactOutputs) ^ 2 :=
      congrArg (fun t : ℝ => t ^ 2) hd
    rw [encode_dist_sq,he] at hs
    have hE := gr8_projection_energy hp x
    have hN := gr8_projection_nearest_sq hp x hfix
    have hcap := hmax P hP
    have hzero : normSq33 (matVec33 P x - y) = 0 := by
      linarith only [hs,hE,hN,hcap,normSq33_nonneg (matVec33 P x - y)]
    refine ⟨P,hP,sub_eq_zero.mp ((normSq33_eq_zero_iff _).mp hzero),?_⟩
    intro R hR
    exact (hmax R hR).trans (by linarith only [hs,hE,hN,hzero])
  rintro ⟨P,hP,rfl,hbest⟩
  have hp := OmegaUnion_subset_Gr8 hP
  constructor
  · rw [actual_wireUnion_closed_eq]
    exact ⟨_,⟨P,hP,gr8_projector_fixes_image hp x⟩,rfl⟩
  apply (sq_eq_sq₀ dist_nonneg infDist_nonneg).mp
  rw [encode_dist_sq,he,le_antisymm (hbest Q hQ) (hmax P hP)]
  exact eq_sub_of_add_eq (gr8_projection_energy hp x).symm

/-- The scalar game is measured in the original coefficient metric.
This includes the zero scaling and the degree-dropping limits. -/
def ConeDistance (K : Set Coefficients) (e : Coefficients → ℝ) : Prop :=
  (∀ a : ℝ, ∀ x ∈ K, a • x ∈ K) ∧
  (∀ y, infDist y K = e y) ∧
  (∀ (a : ℝ) (x : Coefficients), e (a • x) = |a| * e x) ∧ LipschitzWith 1 e

theorem Stable.coneDistance {S : Set Coefficients} (h : Stable S) (hs : S.Nonempty)
    {e : Coefficients → ℝ} (he : ∀ y, infDist y (closure S) = e y) :
    ConeDistance (closure S) e := by
  refine ⟨fun a _ hx => h.all_scalars hs a hx,he,?_,?_⟩
  · intro a x
    rw [←he,←he]
    exact h.distance hs a x
  rw [←show (fun y => infDist y (closure S)) = e from funext he]
  exact lipschitz S

theorem original_cones :
    ConeDistance AScalar.KA (fun y => ⨅ z : AScalar.Candidate, AScalar.score y z) ∧
    (∀ s : Kind, ConeDistance (closure (outputs s)) (BCWire.value s)) ∧
    ConeDistance (closure BCWire.unionImage) BCWire.game := by
  refine ⟨stable_A.coneDistance AScalar.actual_nonempty AScalar.distance_formula,?_,?_⟩
  · intro s
    have hn : (closure (outputs s)).Nonempty :=
      ⟨_,BCWire.lower_output s 0⟩
    exact (stable_BC s).coneDistance (closure_nonempty_iff.mp hn) (BCScalar.distance_formula s)
  rw [←original_targets,exact_closure]
  apply stable_charts.coneDistance charts_nonempty
  intro y
  rw [←exact_closure,original_game]

/-- An open ball with a common strictly positive lower bound can be
centered at an exact-degree unit target, even when the maximizing point
in the compact sphere has lower degree. -/
theorem original_common_ball_iff :
    0 < worst (closure exactOutputs) ↔
      ∃ x ∈ exactShell, ∃ δ : ℝ, 0 < δ ∧ ∀ y : Coefficients, dist x y < δ →
        δ < (⨅ z : AScalar.Candidate, AScalar.score y z) ∧
        δ < BCWire.value .B y ∧ δ < BCWire.value .C y := by
  constructor
  · intro h
    obtain ⟨x,hx,hpos⟩ : ∃ x ∈ exactShell, 0 < infDist x (closure exactOutputs) := by
      by_contra! he
      exact h.not_ge ((shell_supremum _).2 (by rintro _ ⟨v,hv,rfl⟩; exact he _ hv))
    refine ⟨x,hx,_,half_pos hpos,?_⟩
    intro y hy
    have hnear := lower_bound_near x y hy
    rw [original_game y,BCWire.game,lt_min_iff,lt_min_iff] at hnear
    exact hnear
  rintro ⟨x,hx,δ,hδ,h⟩
  have hpos : δ < infDist x (closure exactOutputs) := by
    rw [original_game,BCWire.game,lt_min_iff,lt_min_iff]
    exact h x (by rwa [dist_self])
  exact (hδ.trans hpos).trans_le (le_worst _ x hx.1)

#print axioms ConeDistance
#print axioms Stable.coneDistance
#print axioms original_cones
#print axioms original_common_ball_iff
#print axioms original_coverage_iff
#print axioms original_best_projection
#print axioms original_targets
#print axioms original_game
#print axioms original_maximum
end
end MultiplicationBudget.JointDensity
