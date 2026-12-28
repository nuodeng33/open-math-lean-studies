import SupportMenu

/-! Exact scores for a finite collection of coordinate targets with a possibly
infinite space of parameters. Only the incidence of each target must be closed. -/
open StructureCompetition SupportChoice Set Filter Topology
open scoped Classical
noncomputable section
namespace SpectralMenu

variable {B : Type} {N j : ℕ} (ok : B → Fin N → Prop)

/-- The response space at a parameter, in the usual supremum norm on functions. -/
def axes (x : B) : Submodule ℂ (Fin N → ℂ) where
  carrier := {z | ∀ i, ¬ ok x i → z i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro z y hz hy i hi
    rw [Pi.add_apply, hz i hi, hy i hi, add_zero]
  smul_mem' := by
    intro a z hz i hi
    rw [Pi.smul_apply, hz i hi, smul_zero]

/-- One unit coordinate vector for each requested test. -/
def marks (N : ℕ) : Set (Fin N → ℂ) :=
  range (fun i : Fin N => Pi.single i (1 : ℂ))

/-- A nonempty selection of at most j parameters covers every test. -/
def Covers (j : ℕ) : Prop :=
  ∃ T : Finset B, T.Nonempty ∧ T.card ≤ j ∧ ∀ i : Fin N, ∃ x ∈ T, ok x i

theorem marks_compact (N : ℕ) : IsCompact (marks N) :=
  (Set.finite_range _).isCompact

theorem marks_nonempty (hN : 0 < N) : (marks N).Nonempty :=
  ⟨_, mem_range_self (f := fun i : Fin N => Pi.single i (1 : ℂ)) ⟨0,hN⟩⟩

theorem axes_finite : (range (axes ok)).Finite := by
  let U : Set (Fin N) → Submodule ℂ (Fin N → ℂ) :=
    fun I => axes (fun _ : Unit => fun i => i ∈ I) ()
  refine (Set.finite_range U).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨{i | ok x i}, rfl⟩

theorem axes_upper [TopologicalSpace B] (hclosed : ∀ i, IsClosed {x | ok x i}) :
    Upper (axes ok) := by
  intro x
  have keep : ∀ᶠ y in 𝓝 x, ∀ i, ¬ ok x i → ¬ ok y i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : ok x i
    · exact Eventually.of_forall fun _ h => False.elim (h hi)
    · have h : ∀ᶠ y in 𝓝 x, ¬ ok y i := (hclosed i).isOpen_compl.mem_nhds hi
      exact h.mono fun _ hy _ => hy
  exact keep.mono fun _ hy _ hz i hi => hz i (hy i hi)

/-- A coordinate is either attained exactly or at distance at least one
from every permitted response, with the zero vector attaining that distance. -/
theorem axes_error (x : B) (i : Fin N) :
    strategyErr (rows (axes ok)) x (Pi.single i (1 : ℂ)) =
      if ok x i then 0 else 1 := by
  rw [strategyErr_eq_infDist_S]
  have hz : (0 : Fin N → ℂ) ∈ rows (axes ok) x := (axes ok x).zero_mem
  split
  · rename_i h
    apply Metric.infDist_zero_of_mem
    intro k hk
    have hki : k ≠ i := by rintro rfl; exact hk h
    rw [Pi.single_eq_of_ne hki]
  · rename_i h
    apply le_antisymm
    · refine (Metric.infDist_le_dist_of_mem hz).trans ?_
      rw [dist_zero_right, Pi.norm_single, norm_one]
    · apply (Metric.le_infDist ⟨0,hz⟩).mpr
      intro z hmem
      have hzi : z i = 0 := hmem i h
      refine le_trans ?_ (dist_le_pi_dist _ z i)
      rw [hzi, Pi.single_eq_same, dist_zero_right, norm_one]

/-- The full finite list of tests can use one witness per coordinate. -/
theorem covers_large (hN : 0 < N) (hj : N ≤ j) :
    Covers ok j ↔ ∀ i : Fin N, ∃ x, ok x i := by
  constructor
  · rintro ⟨T,_,_,h⟩ i
    obtain ⟨x,_,hx⟩ := h i
    exact ⟨x,hx⟩
  · intro h
    choose f hf using h
    let k : Fin N := ⟨0,hN⟩
    refine ⟨Finset.univ.image f,
      ⟨f k,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,?_,?_⟩
    · refine Finset.card_image_le.trans ?_
      simpa using hj
    · exact fun i => ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_univ _),hf i⟩

variable [Nonempty B]

/-- The infimum is attained in either case, without any finiteness assumption on B. -/
theorem axes_score (hN : 0 < N) (hj : 0 < j) :
    W (rows (axes ok)) (marks N) j = if Covers ok j then 0 else 1 := by
  have hK := marks_compact N
  have hne := marks_nonempty hN
  split
  · rename_i h
    obtain ⟨T,hT,hjT,hcov⟩ := h
    apply le_antisymm
    · refine (W_le_menuErr _ hK hne T hT hjT).trans ?_
      apply (menuErr_le_iff _ hne T hT _ hK).mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨x,hx,hi⟩ := hcov i
      refine (Finset.inf'_le (f := fun y =>
        strategyErr (rows (axes ok)) y (Pi.single i (1 : ℂ))) hx).trans ?_
      rw [axes_error, ite_eq_left hi]
    · apply le_csInf (W_set_nonempty _ _ hj)
      rintro _ ⟨S,hS,_,rfl⟩
      exact menuErr_nonneg _ hK hne S hS
  · rename_i h
    apply le_antisymm
    · let x := Classical.arbitrary B
      have hx := Finset.singleton_nonempty x
      refine (W_le_menuErr _ hK hne {x} hx (by simpa using (show 1 ≤ j from hj))).trans ?_
      apply (menuErr_le_iff _ hne {x} hx _ hK).mpr
      rintro _ ⟨i,rfl⟩
      rw [menuPointErr, Finset.inf'_singleton, axes_error]
      split
      · exact zero_le_one
      · exact le_rfl
    · apply le_csInf (W_set_nonempty _ _ hj)
      rintro _ ⟨T,hT,hjT,rfl⟩
      have hm : ¬ ∀ i : Fin N, ∃ x ∈ T, ok x i := fun ha => h ⟨T,hT,hjT,ha⟩
      obtain ⟨i,hi⟩ := not_forall.mp hm
      refine le_trans ?_ (menuPointErr_le_menuErr _ hK T hT (mem_range_self i))
      apply Finset.le_inf'
      intro x hx
      rw [axes_error, ite_eq_right (fun ho => hi ⟨x,hx,ho⟩)]

theorem covers_iff_W_le_zero (hN : 0 < N) (hj : 0 < j) :
    Covers ok j ↔ W (rows (axes ok)) (marks N) j ≤ 0 := by
  rw [axes_score ok hN hj]
  by_cases h : Covers ok j <;> simp [h]

/-- The adaptive score stabilizes by budget N, even for infinite B. -/
theorem axes_adaptive (hN : 0 < N) :
    W_inf (rows (axes ok)) (marks N) =
      if ∀ i : Fin N, ∃ x, ok x i then 0 else 1 := by
  apply tendsto_nhds_unique (tendsto_W_atTop (rows (axes ok))
    (marks_compact N) (marks_nonempty hN) (fun x => ⟨0,(axes ok x).zero_mem⟩))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with j hj
  rw [axes_score ok hN (hN.trans_le hj)]
  simp only [covers_large ok hN hj]

/-- Full individual reachability and failure of one simultaneous choice
give a gap of exactly one. -/
theorem axes_gap (hN : 0 < N) (hall : ∀ i : Fin N, ∃ x, ok x i)
    (hm : ¬ Covers ok 1) : Gamma (rows (axes ok)) (marks N) = 1 := by
  rw [Gamma, E_fixed, axes_score ok hN Nat.zero_lt_one, axes_adaptive ok hN,
    ite_eq_right hm, ite_eq_left hall, sub_zero]

variable [TopologicalSpace B]

/-- Both families of components of the original incidence are inhabited. -/
theorem axes_components :
    Nonempty (ConnectedComponents (robustLocus (out (axes ok)))) ∧
    Nonempty (ConnectedComponents (stableCore (out (axes ok)))) := by
  obtain ⟨_,hc,hs,_⟩ := SupportChoice.realize (axes ok) (axes_finite ok)
    (Classical.arbitrary B)
  obtain ⟨x,hx⟩ := hc.nonempty
  exact ⟨⟨ConnectedComponents.mk ⟨x,hs hx⟩⟩,
    ⟨ConnectedComponents.mk ⟨x,robustLocus_subset_stableCore _ (hs hx)⟩⟩⟩

/-- The original incidence space realizes both optima. Every continuous
surjective presentation has the same lower bounds when the corresponding
strategy space is nonempty. -/
def Intrinsic (j : ℕ) (score : ℝ) : Prop :=
  W (rows (axes ok)) (marks N) j = score ∧
  W_R (out (axes ok)) (marks N) j = score ∧
  W_M (out (axes ok)) (marks N) j = score ∧
  ∀ (D : Type) [TopologicalSpace D] (q : D → Pts (axes ok)),
    Continuous q → Function.Surjective q →
    (Nonempty (ConnectedComponents (robustLocus (out (axes ok) ∘ q))) →
       score ≤ W_R (out (axes ok) ∘ q) (marks N) j) ∧
    (Nonempty (ConnectedComponents (stableCore (out (axes ok) ∘ q))) →
       score ≤ W_M (out (axes ok) ∘ q) (marks N) j)

/-- Convert a combinatorial coverage criterion into the two intrinsic minima. -/
theorem intrinsic_of_iff (hN : 0 < N) (hj : 0 < j)
    (hclosed : ∀ i, IsClosed {x | ok x i}) {C : Prop} [Decidable C]
    (he : Covers ok j ↔ C) : Intrinsic ok j (if C then 0 else 1) := by
  have hval : W (rows (axes ok)) (marks N) j = if C then 0 else 1 := by
    rw [axes_score ok hN hj]
    by_cases hc : C
    · simp [hc, he.mpr hc]
    · simp [hc, mt he.mp hc]
  obtain ⟨hr,hm,hq⟩ := SupportChoice.minimum (axes ok) (axes_upper ok hclosed)
    (axes_finite ok) (marks_compact N) (marks_nonempty hN) hj
  refine ⟨hval,hr.trans hval,hm.trans hval,?_⟩
  rw [← hval]
  exact hq

end SpectralMenu
end
