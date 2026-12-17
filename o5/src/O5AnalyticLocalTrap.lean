module

public import O5ReluResonantEnergyLimit

@[expose] public section

/-! A local cost bound yields global convergence to a repeatedly visited
point. The proof needs neither smoothness nor a fixed active face, and is
the topological trapping step used by either physical KL argument. -/
open Filter Set
open scoped Topology

namespace MAIS.O5AnalyticTrap

variable {X : Type*} [PseudoMetricSpace X]

private theorem first_level_on_interval {f : ℝ → ℝ} {a b R : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a < R) (hb : R ≤ f b) :
    ∃ t ∈ Icc a b, f t = R ∧ ∀ u ∈ Icc a t, f u ≤ R := by
  let S := Icc a b ∩ f ⁻¹' ({R} : Set ℝ)
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hSn : S.Nonempty := by
    obtain ⟨t,htI,ht⟩ := intermediate_value_Icc hab hf (show R ∈ Icc (f a) (f b) from ⟨ha.le,hb⟩)
    exact ⟨t,htI,ht⟩
  obtain ⟨t,ht⟩ := hS.exists_isLeast hSn
  have htI : t ∈ Icc a b := ht.1.1
  have htR : f t = R := ht.1.2
  refine ⟨t,htI,htR,?_⟩
  intro u hu
  by_contra! hbad
  have hut : u < t := lt_of_le_of_ne hu.2 (fun h => by rw [h,htR] at hbad; exact lt_irrefl _ hbad)
  have hsub : Icc a u ⊆ Icc a b := fun z hz => ⟨hz.1,hz.2.trans (hu.2.trans htI.2)⟩
  obtain ⟨z,hz,hzR⟩ := intermediate_value_Icc hu.1 (hf.mono hsub)
    (show R ∈ Icc (f a) (f u) from ⟨ha.le,hbad.le⟩)
  exact (not_lt_of_ge (ht.2 ⟨hsub hz,hzR⟩)) (hz.2.trans_lt hut)

/-- On the event that a path's variation budget applies as long as it
stays within the ball, arriving with sufficiently small remaining
budget prevents any later escape from that ball. -/
theorem no_exit_of_local_cost {u : ℝ → X} {z : X} {E : ℝ → ℝ} {T R C a : ℝ}
    (hC : 0 ≤ C) (hu : ContinuousOn u (Ici T)) (ha : T ≤ a)
    (hn : ∀ t ≥ T, 0 ≤ E t)
    (hStart : dist (u a) z+C*E a < R)
    (hBound : ∀ p q, T ≤ p → p ≤ q → (∀ t ∈ Icc p q, dist (u t) z ≤ R) →
      dist (u q) (u p) ≤ C*(E p-E q)) :
    ∀ t ≥ a, dist (u t) z < R := by
  intro b hb
  by_contra! hbad
  let f t := dist (u t) z
  have hu' : ContinuousOn u (Icc a b) := hu.mono fun _ ht => ha.trans ht.1
  have hf : ContinuousOn f (Icc a b) :=
    continuous_dist.comp_continuousOn (hu'.prodMk continuousOn_const)
  have hSmall : f a < R := lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hC (hn a ha))) hStart
  obtain ⟨t,ht,heq,hStay⟩ := first_level_on_interval hb hf hSmall hbad
  have hDist := hBound a t ha ht.1 hStay
  have hSmall' : f t < R := calc
    _ ≤ dist (u t) (u a)+f a := dist_triangle _ _ _
    _ ≤ C*(E a-E t)+ f a := add_le_add_left hDist _
    _ ≤ f a+C*E a := by
      nlinarith only [mul_nonneg hC (hn t (ha.trans ht.1))]
    _ < R := hStart
  exact (not_lt_of_ge heq.ge) hSmall'

/-- A single returning cluster point and a vanishing local budget imply
convergence. This works for both smooth flows and actual a.e. Clarke
paths once the original local energy estimate is available. -/
theorem tendsto_of_local_cost {u : ℝ → X} {z : X} {E : ℝ → ℝ} {T R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hu : ContinuousOn u (Ici T))
    (hn : ∀ t ≥ T, 0 ≤ E t) (hE : Tendsto E atTop (𝓝 0))
    (hVisit : ∀ r > 0, ∃ᶠ t in atTop, dist (u t) z < r)
    (hBound : ∀ p q, T ≤ p → p ≤ q → (∀ t ∈ Icc p q, dist (u t) z ≤ R) →
      dist (u q) (u p) ≤ C*(E p-E q)) :
    Tendsto u atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := min R ε/2
  have hr : 0 < r := half_pos (lt_min hR hε)
  have hCE : Tendsto (fun t => C*E t) atTop (𝓝 0) := by simpa using hE.const_mul C
  obtain ⟨a,haNear,haT,haBudget⟩ := ((hVisit r hr).and_eventually
    ((eventually_ge_atTop T).and (hCE.eventually_lt_const hr))).exists
  have hStart : dist (u a) z+C*E a < R := by
    dsimp [r] at haNear haBudget
    linarith only [haNear,haBudget,min_le_left R ε]
  have hStay := no_exit_of_local_cost hC hu haT hn hStart hBound
  filter_upwards [eventually_ge_atTop a] with b hb
  have hDist := hBound a b haT hb (fun t ht => (hStay t ht.1).le)
  calc
    dist (u b) z ≤ dist (u b) (u a)+dist (u a) z := dist_triangle _ _ _
    _ ≤ C*(E a-E b)+dist (u a) z := add_le_add_left hDist _
    _ ≤ C*E a+dist (u a) z := by
      nlinarith only [mul_nonneg hC (hn b (haT.trans hb))]
    _ < ε := by
      dsimp [r] at haNear haBudget
      linarith only [haNear,haBudget,min_le_right R ε]

#print axioms tendsto_of_local_cost
end MAIS.O5AnalyticTrap
