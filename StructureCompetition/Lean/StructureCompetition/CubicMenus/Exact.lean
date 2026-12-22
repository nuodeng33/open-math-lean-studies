module

public import StructureCompetition.CubicMenus.Native

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

/-- Cone-free version of the zero-error criterion for any closed family. -/
theorem W_zero_iff_cover {X ι : Type*} [MetricSpace X] [Finite ι] [Nonempty ι]
    (S : ι → Set X) (hc : ∀ i, IsClosed (S i)) (hne : ∀ i, (S i).Nonempty)
    {K : Set X} (hK : IsCompact K) (hneK : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    W S K j = 0 ↔ (∃ T : Finset ι, T.Nonempty ∧ T.card ≤ j ∧ K ⊆ ⋃ i ∈ T, S i) := by
  have hn : 0 ≤ W S K j := by
    apply Real.sInf_nonneg
    rintro _ ⟨T,hT,_,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨x,_,rfl⟩
    exact menuPointErr_nonneg _ _ _ _
  have he (i : ι) : {x | strategyErr S i x ≤ 0} = S i := by
    ext x
    change Metric.infDist x (closure (S i)) ≤ 0 ↔ _
    rw [(hc i).closure_eq,(Metric.infDist_nonneg (x := x) (s := S i)).ge_iff_eq']
    exact ((hc i).mem_iff_infDist_zero (hne i)).symm
  rw [← hn.ge_iff_eq', W_le_iff_closed_nbhd_cover S hK hneK hj]
  simp only [he]

lemma sphere_mem_iff (ht : 1 ≤ t) (Y : HermitianMat 𝕜 n) :
    schattenEquiv 𝕜 n ht Y ∈ Metric.sphere 0 1 ↔ MatrixPolynomial.schattenNorm t Y = 1 := by
  rw [Metric.mem_sphere,dist_zero_right,norm_schattenEquiv]

lemma ball_mem_iff (ht : 1 ≤ t) (Y : HermitianMat 𝕜 n) :
    schattenEquiv 𝕜 n ht Y ∈ Metric.closedBall 0 1 ↔ MatrixPolynomial.schattenNorm t Y ≤ 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,norm_schattenEquiv]

lemma test_nonempty (ht : 1 ≤ t) (hn : 0 < n) {K : Set (Schatten 𝕜 n ht)}
    (hSK : Metric.sphere 0 1 ⊆ K) : K.Nonempty := by
  obtain ⟨Y,hY⟩ := sphere_nonempty 𝕜 hn (show 0 < t by linarith)
  exact ⟨_,hSK ((sphere_mem_iff ht Y).mpr hY)⟩

lemma normCut_cover_iff (ht : 1 ≤ t) (K : Set (Schatten 𝕜 n ht))
    (T : Finset (Fin (n+1))) :
    K ⊆ ⋃ p ∈ T, normCut ht b p ↔
      schattenEquiv 𝕜 n ht ⁻¹' K ⊆ ⋃ p ∈ T, cut b p := by
  constructor
  · intro h Y hY
    obtain ⟨p,hp,hy⟩ := Set.mem_iUnion₂.mp (h (Set.mem_preimage.mp hY))
    exact Set.mem_iUnion₂.mpr ⟨p,hp,(mem_normCut ht b p Y).mp hy⟩
  · intro h Z hZ
    obtain ⟨Y,rfl⟩ := (schattenEquiv 𝕜 n ht).surjective Z
    obtain ⟨p,hp,hy⟩ := Set.mem_iUnion₂.mp (h (Set.mem_preimage.mpr hZ))
    exact Set.mem_iUnion₂.mpr ⟨p,hp,(mem_normCut ht b p Y).mpr hy⟩

theorem normCut_zero_iff (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1)
    {j : ℕ} (hj : 1 ≤ j) :
    W (normCut ht (2*a^3)) K j = 0 ↔ cutCount n (outlierCap n (2*a^3) t) ≤ j := by
  rw [W_zero_iff_cover _ (normCut_closed ht ha) (normCut_nonempty ht ha)
    hK (test_nonempty ht hn hSK) hj]
  simp_rw [normCut_cover_iff]
  exact cut_cover_threshold hn (by positivity) (by linarith)
    (fun Y hY => hSK ((sphere_mem_iff ht Y).mpr hY))
    (fun Y hY => (ball_mem_iff ht Y).mp (hKB hY)) j

/-- Theorem 1 in the native robust and stable component metrics. -/
theorem cubic_threshold (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1)
    {j : ℕ} (hj : 1 ≤ j) :
    let k := cutCount n (outlierCap n (2*a^3) t)
    W_inf_R (cubic ht a) K = 0 ∧ W_inf_M (cubic ht a) K = 0 ∧
    W_R (cubic ht a) K j = W_M (cubic ht a) K j ∧
    (W_R (cubic ht a) K j = 0 ↔ k ≤ j) ∧ (0 < W_R (cubic ht a) K j ↔ j < k) := by
  intro k
  obtain ⟨h₁,h₂,h⟩ := cubic_menus ht ha hK (test_nonempty ht hn hSK)
  obtain ⟨hr,hm⟩ := h j hj
  have he : W_R (cubic ht a) K j = 0 ↔ k ≤ j := by
    rw [hr,normCut_zero_iff ht ha hn hK hSK hKB hj]
  have hn' : 0 ≤ W_R (cubic ht a) K j := by
    apply Real.sInf_nonneg
    rintro _ ⟨T,hT,_,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨x,_,rfl⟩
    exact menuPointErr_nonneg _ _ _ _
  exact ⟨h₁,h₂,hr.trans hm.symm,he,by rw [lt_iff_le_and_ne,and_iff_right hn',
    ne_comm,ne_eq,he,not_le]⟩

/-- The one-member boundary is strict. At 2N=n, the one-member error vanishes. -/
theorem cubic_strict_advantage (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    0 < W_R (cubic ht a) K 1 ↔ n < 2 * outlierCap n (2*a^3) t :=
  (cubic_threshold ht ha hn hK hSK hKB le_rfl).2.2.2.2.trans
    (cutCount_gt_one_iff (outlierCap_le _ _ _))

theorem cubic_ball_sphere (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {j : ℕ} (hj : 1 ≤ j) :
    let f := cubic (𝕜 := 𝕜) (n := n) ht a
    let k := (n+1) / (n - outlierCap n (2*a^3) t + 1)
    (W_R f (Metric.closedBall 0 1) j = 0 ↔ k ≤ j) ∧
    (W_R f (Metric.sphere 0 1) j = 0 ↔ k ≤ j) := by
  intro f k
  have he : k = cutCount n (outlierCap n (2*a^3) t) :=
    (cutCount_eq_div (outlierCap_le _ _ _)).symm
  rw [he]
  exact ⟨(cubic_threshold ht ha hn (isCompact_closedBall _ _)
    Metric.sphere_subset_closedBall Set.Subset.rfl hj).2.2.2.1,
    (cubic_threshold ht ha hn (isCompact_sphere _ _)
    Set.Subset.rfl Metric.sphere_subset_closedBall hj).2.2.2.1⟩

/-- The normalized private-target regime requires all n+1 members,
already on the sphere. -/
theorem small_height_count (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t) (ha : 0 < a)
    (hn : 0 < n) (hsmall : 2*a^3 < (n:ℝ)^(-(1/t))) {j : ℕ} (hj : 1 ≤ j) :
    W_R (cubic (𝕜 := 𝕜) (n := n) ht a) (Metric.sphere 0 1) j = 0 ↔ n+1 ≤ j := by
  have hc := (cap_eq_order_iff (show 0 < 2*a^3 by positivity) (show 0 < t by linarith)
    hn).mpr hsmall
  simpa only [hc,Nat.sub_self,Nat.zero_add,Nat.div_one] using (cubic_ball_sphere 𝕜 ht ha hn hj).2

universe u

/-- Values attained by all input-preserving presentations admitting
at least one menu. This formulation avoids artificial optima from
evaluating the real infimum over a genuinely empty set of menus. -/
def admissibleErrors {𝕜 : Type u} [RCLike 𝕜] {ht : 1 ≤ t} (a : ℝ)
    (K : Set (Schatten 𝕜 n ht)) (j : ℕ)
    (L : ∀ {Q : Type u} [TopologicalSpace Q], (Q → Schatten 𝕜 n ht) → Set Q)
    (E : ∀ {Q : Type u} [TopologicalSpace Q], (Q → Schatten 𝕜 n ht) → Set (Schatten 𝕜 n ht) → ℕ → ℝ) :
    Set ℝ :=
  {r | ∃ (Q : Type u) (_ : TopologicalSpace Q) (q : Q → HermitianMat 𝕜 n),
    Continuous q ∧ Function.Surjective q ∧ Nonempty (ConnectedComponents (L (cubic ht a ∘ q))) ∧
    E (cubic ht a ∘ q) K j = r}

/-- Both minima are actually attained by the identity presentation. -/
theorem cubic_presentation_isLeast (ht : 1 ≤ t) (ha : 0 < a)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hne : K.Nonempty)
    {j : ℕ} (hj : 1 ≤ j) :
    IsLeast (admissibleErrors a K j robustLocus W_R) (W (normCut ht (2*a^3)) K j) ∧
    IsLeast (admissibleErrors a K j stableCore W_M) (W (normCut ht (2*a^3)) K j) := by
  obtain ⟨hr,hm⟩ := (cubic_menus ht ha hK hne).2.2 j hj
  constructor
  · refine ⟨⟨_,inferInstance,id,continuous_id,Function.surjective_id,
      cubic_robust_nonempty ht a,hr⟩,?_⟩
    rintro _ ⟨_,_,_,hc,hs,h,rfl⟩
    exact (cubic_presentation_minimality ht ha hK hne hc hs hj).2.1 h
  · refine ⟨⟨_,inferInstance,id,continuous_id,Function.surjective_id,
      cubic_stable_nonempty ht a,hm⟩,?_⟩
    rintro _ ⟨_,_,_,hc,hs,h,rfl⟩
    exact (cubic_presentation_minimality ht ha hK hne hc hs hj).2.2 h

end StructureCompetition.CubicMenus
