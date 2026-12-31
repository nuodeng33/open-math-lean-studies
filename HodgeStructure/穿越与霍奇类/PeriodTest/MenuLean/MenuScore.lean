import MenuComponents

/-! Exact equality between the two monograph widths and
the directly computed, simultaneous, pointwise minimum. -/

open StructureCompetition Set Topology
noncomputable section
namespace PeriodMenu
variable {J H : Type} [NormedAddCommGroup H] (a : J → unitInterval → H)
    (z : unitInterval → H)

def price (T : Finset J) (hT : T.Nonempty) :=
  sSup (range fun t => T.inf' hT (fun j => dist (z t) (a j t)))

def width (k : ℕ) :=
  sInf {r : ℝ | ∃ (T : Finset J) (hT : T.Nonempty), T.card ≤ k ∧ r = price a z T hT}

variable [Fintype J]

theorem menu_score (T : Finset J) (hT : T.Nonempty) :
    menuErr (rows a) (test a z) T hT = price a z T hT := by
  unfold menuErr test price
  rw [← range_comp]
  simp only [Function.comp_def,menuPointErr,row_distance]

theorem row_width (k : ℕ) :
    W (rows a) (test a z) k = width a z k := by
  simp only [W,width,menu_score]

variable [TopologicalSpace J] [DiscreteTopology J] [Nonempty J]

omit [TopologicalSpace J] [DiscreteTopology J] in
theorem partition (ha : ∀ j, Continuous (a j)) (hz : Continuous z)
    {I : Type} (pieces : I → Set (J × unitInterval))
    (label : ∀ i, ∃ j : J, pieces i = slice j)
    (full : ∀ j : J, ∃ i, slice j ⊆ pieces i) {k : ℕ} (hk : 1 ≤ k) :
    W (fun i => out a '' pieces i) (test a z) k = width a z k := by
  have : Nonempty I := ⟨(full (Classical.arbitrary J)).choose⟩
  rw [← row_width]
  apply le_antisymm
  · apply W_le_of_domination _ _ (test_compact a ha z hz) (test_nonempty a z)
      (rows_nonempty a) _ hk
    intro j
    obtain ⟨i,hi⟩ := full j
    refine ⟨i,closure_mono ?_⟩
    rw [← slice_output]
    exact image_mono hi
  · have hn (i : I) : (out a '' pieces i).Nonempty := by
      obtain ⟨j,hj⟩ := label i
      rw [hj,slice_output]
      exact rows_nonempty a j
    apply W_le_of_domination _ _ (test_compact a ha z hz) (test_nonempty a z)
      hn _ hk
    intro i
    obtain ⟨j,hj⟩ := label i
    refine ⟨j,closure_mono ?_⟩
    change out a '' pieces i ⊆ rows a j
    rw [hj,slice_output]

theorem robust_price (ha : ∀ j, Continuous (a j)) (hz : Continuous z)
    (sep : ∀ t, Function.Injective fun j => a j t)
    {k : ℕ} (hk : 1 ≤ k) :
    W_R (out a) (test a z) k = width a z k := by
  apply partition a z ha hz (componentSet (out a)) (robust_label a ha sep) _ hk
  intro j
  apply connected_subset_robustLocus_subset_component _ (slice_connected j)
  rw [robust_all a ha sep]
  exact subset_univ _

theorem stable_price (ha : ∀ j, Continuous (a j)) (hz : Continuous z)
    (sep : ∀ t, Function.Injective fun j => a j t)
    {k : ℕ} (hk : 1 ≤ k) :
    W_M (out a) (test a z) k = width a z k := by
  apply partition a z ha hz (stableComponentSet (out a)) (stable_label a ha sep) _ hk
  intro j
  refine (connected_subset_stableCore_subset_component _ (slice_connected j) ?_).exists
  rw [stable_all a ha sep]
  exact subset_univ _

omit [TopologicalSpace J] [DiscreteTopology J] in
theorem adaptive_price : W_inf_target (out a) (test a z) =
    price a z Finset.univ Finset.univ_nonempty := by
  unfold W_inf_target price test
  rw [← range_comp]
  apply congrArg sSup
  apply congrArg range
  funext t
  simp only [Function.comp_apply, Metric.infDist_closure]
  apply le_antisymm
  · apply Finset.le_inf'
    intro j _
    have h : frame a t (a j t) ∈ range (out a) := ⟨(j,t),rfl⟩
    exact (Metric.infDist_le_dist_of_mem h).trans (same_time a j t (z t))
  · apply (Metric.le_infDist (range_nonempty _)).mpr
    rintro _ ⟨⟨j,s⟩,rfl⟩
    exact (Finset.inf'_le (f := fun i => dist (z t) (a i t))
      (Finset.mem_univ j)).trans (dislocated a j t s (z t))

theorem adaptive_equal (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t) :
    W_inf_R (out a) (test a z) = price a z Finset.univ Finset.univ_nonempty ∧
    W_inf_M (out a) (test a z) = price a z Finset.univ Finset.univ_nonempty := by
  rw [← adaptive_price]
  refine ⟨W_inf_R_eq_target _ _ ?_,W_inf_M_eq_target _ _ ?_⟩
  · rw [robust_all a ha sep,image_univ]
  · rw [stable_all a ha sep,image_univ]

omit [TopologicalSpace J] [DiscreteTopology J] in
theorem adaptive_bound {ε : ℝ} (cover : ∀ t, ∃ j, dist (z t) (a j t) ≤ ε) :
    W_inf_target (out a) (test a z) ≤ ε := by
  rw [adaptive_price]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t,rfl⟩
  obtain ⟨j,hj⟩ := cover t
  exact (Finset.inf'_le (f := fun i => dist (z t) (a i t)) (Finset.mem_univ j)).trans hj

end PeriodMenu
