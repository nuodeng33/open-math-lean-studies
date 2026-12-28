module

public import StructureCompetition.CubicMenus.LimitSignature
public import StructureCompetition.MatrixPolynomial.CubeHomeomorph

/-!
# The cubic menus at and near zero (CUBIC-MENUS §2)

The zero-height cuts retain their labels. Evaluating the polynomial at
the zero parameter instead gives one actual component. The comparison
uses the same Schatten metric throughout.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open MatrixPolynomial OddPosLeadPoly Filter Topology
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {a t : ℝ}

/-- Recomputing the locus after changing the codomain metric still
gives the entire space at parameter zero. -/
theorem cubic_zero_robust (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (ht : 1 ≤ t) :
    robustLocus (cubic (𝕜 := 𝕜) (n := n) ht 0) = Set.univ := by
  rw [cubic, RankOneAtom.robustLocus_post_homeomorph, cube_robustLocus_eq_univ]

lemma cubic_zero_components (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (ht : 1 ≤ t) :
    Subsingleton (ConnectedComponents (robustLocus (cubic (𝕜 := 𝕜) (n := n) ht 0))) := by
  rw [cubic, RankOneAtom.robustLocus_post_homeomorph]
  exact cube_subsingleton_components

lemma cubic_zero_output (ht : 1 ≤ t)
    (c : ConnectedComponents (robustLocus (cubic (𝕜 := 𝕜) (n := n) ht 0))) :
    cubic ht 0 '' componentSet (cubic ht 0) c = Set.univ := by
  let _ := cubic_zero_components 𝕜 n ht
  have he : componentSet (cubic ht 0) c = Set.univ := by
    apply Set.eq_univ_of_forall
    intro A
    exact ⟨by rw [cubic_zero_robust]; exact Set.mem_univ _, Subsingleton.elim _ _⟩
  rw [he, Set.image_univ, cubic]
  exact ((schattenEquiv 𝕜 n ht).surjective.comp (surjective_matPoly (cubicPoly 0))).range_eq

theorem cubic_zero_one_strategy (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (ht : 1 ≤ t) :
    ∃! c, cubic (𝕜 := 𝕜) (n := n) ht 0 '' componentSet (cubic ht 0) c = Set.univ := by
  let _ := cubic_zero_components 𝕜 n ht
  obtain ⟨c⟩ := cubic_robust_nonempty (𝕜 := 𝕜) (n := n) ht 0
  exact ⟨c, cubic_zero_output ht c, fun _ _ => Subsingleton.elim _ _⟩

theorem cubic_zero_errors (ht : 1 ≤ t) {K : Set (Schatten 𝕜 n ht)}
    (hK : IsCompact K) (hne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    W_R (cubic ht 0) K j = 0 ∧ W_M (cubic ht 0) K j = 0 := by
  have := cubic_robust_nonempty (𝕜 := 𝕜) (n := n) ht 0
  have := cubic_stable_nonempty (𝕜 := 𝕜) (n := n) ht 0
  have h : W_R (cubic ht 0) K j = 0 :=
    W_zero_of_full_outputs (fun c => cubic ht 0 '' componentSet (cubic ht 0) c)
      (cubic_zero_output ht) hne hj
  exact ⟨h, (W_M_eq_W_R_of_stableCore_eq_robustLocus _ (cubic_loci ht 0) hK hne hj).symm.trans h⟩

private lemma W_nonneg_auxiliary {X ι : Type*} [PseudoMetricSpace X] (S : ι → Set X)
    (K : Set X) (j : ℕ) : 0 ≤ W S K j := by
  apply Real.sInf_nonneg
  rintro _ ⟨T, hT, _, rfl⟩
  apply Real.sSup_nonneg
  rintro _ ⟨x, _, rfl⟩
  exact menuPointErr_nonneg _ _ _ _

/-- Identity attains both minima at parameter zero. -/
theorem cubic_zero_presentation_isLeast (ht : 1 ≤ t) {K : Set (Schatten 𝕜 n ht)}
    (hK : IsCompact K) (hne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    IsLeast (admissibleErrors 0 K j robustLocus W_R) 0 ∧
    IsLeast (admissibleErrors 0 K j stableCore W_M) 0 := by
  obtain ⟨hr, hm⟩ := cubic_zero_errors ht hK hne hj
  constructor
  · refine ⟨⟨_, inferInstance, id, continuous_id, Function.surjective_id,
      cubic_robust_nonempty ht 0, hr⟩, ?_⟩
    rintro _ ⟨_, _, _, _, _, _, rfl⟩
    exact W_nonneg_auxiliary _ _ _
  · refine ⟨⟨_, inferInstance, id, continuous_id, Function.surjective_id,
      cubic_stable_nonempty ht 0, hm⟩, ?_⟩
    rintro _ ⟨_, _, _, _, _, _, rfl⟩
    exact W_nonneg_auxiliary _ _ _

/-- For positive parameters, compare the true robust and stable menu
errors with the true robust error of the square signed-atom model. -/
theorem cubic_square_error_bound (ht : 1 ≤ t) (hn : 2 ≤ n) (ha : 0 < a)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hne : K.Nonempty)
    {j : ℕ} (hj : 1 ≤ j) :
    W_R (cubic ht a) K j = W_M (cubic ht a) K j ∧
    0 ≤ W_R (squareEffective ht) K j - W_R (cubic ht a) K j ∧
    W_R (squareEffective ht) K j - W_R (cubic ht a) K j ≤ (n : ℝ) ^ (1/t) * (2*a^3) := by
  obtain ⟨hr, hm⟩ := (cubic_menus ht ha hK hne).2.2 j hj
  rw [hr, hm, ← normCut_zero_eq_squareEffective ht hn]
  exact ⟨rfl, W_normCut_diff ht (by positivity) hK hne hj⟩

/-- One right neighborhood of zero works simultaneously for every
compact test set and every positive menu capacity. -/
theorem cubic_uniform_limit (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ K : Set (Schatten 𝕜 n ht), IsCompact K → K.Nonempty →
      ∀ j : ℕ, 1 ≤ j →
        dist (W_R (cubic ht a) K j) (W_R (squareEffective ht) K j) < ε ∧
        dist (W_M (cubic ht a) K j) (W_R (squareEffective ht) K j) < ε := by
  have hlim : Tendsto (fun a : ℝ => (n : ℝ) ^ (1/t) * (2*a^3)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => (n : ℝ) ^ (1/t) * (2*a^3)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with a ha he K hK hne j hj
  obtain ⟨hr, hl, hu⟩ := cubic_square_error_bound ht hn (show 0 < a from ha) hK hne hj
  rw [← hr, dist_comm, Real.dist_eq, abs_of_nonneg hl]
  exact ⟨hu.trans_lt he, hu.trans_lt he⟩

/-- Both native cubic policies tend to the robust signature error of the
square model. -/
theorem cubic_tendsto_squareEffective (ht : 1 ≤ t) (hn : 2 ≤ n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hne : K.Nonempty)
    {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun a => W_R (cubic ht a) K j) (𝓝[>] 0) (𝓝 (W_R (squareEffective ht) K j)) ∧
    Tendsto (fun a => W_M (cubic ht a) K j) (𝓝[>] 0) (𝓝 (W_R (squareEffective ht) K j)) := by
  constructor
  · exact Metric.tendsto_nhds.mpr (fun _ hε =>
      (cubic_uniform_limit 𝕜 ht hn hε).mono fun _ h => (h K hK hne j hj).1)
  · exact Metric.tendsto_nhds.mpr (fun _ hε =>
      (cubic_uniform_limit 𝕜 ht hn hε).mono fun _ h => (h K hK hne j hj).2)

/-- Above the signature count, the positive-parameter errors vanish
on every nonempty compact test set, with no smallness restriction. -/
theorem cubic_full_capacity (ht : 1 ≤ t) (ha : 0 < a)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hne : K.Nonempty)
    {j : ℕ} (hj : n < j) :
    W_R (cubic ht a) K j = 0 ∧ W_M (cubic ht a) K j = 0 := by
  have hpos : 1 ≤ j := by omega
  obtain ⟨hr, hm⟩ := (cubic_menus ht ha hK hne).2.2 j hpos
  have hzero : W (normCut ht (2*a^3)) K j = 0 := by
    apply (W_zero_iff_cover _ (normCut_closed ht ha) (normCut_nonempty ht ha) hK hne hpos).mpr
    refine ⟨Finset.univ, Finset.univ_nonempty, by rw [Finset.card_fin]; exact hj, ?_⟩
    simpa only [Finset.mem_univ, Set.iUnion_true, normCut_union 𝕜 n ht ha] using Set.subset_univ K
  exact ⟨hr.trans hzero, hm.trans hzero⟩

end StructureCompetition.CubicMenus
