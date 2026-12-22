module

public import StructureCompetition.MatrixPolynomial.Main

/-! Full-space menu errors in the extended nonnegative reals.
The menu precedes the supremum over targets. The pointwise choice
afterwards uses the same distances to closed outputs as in Basic. -/

@[expose] public section

open scoped ENNReal

namespace StructureCompetition.MatrixPolynomial

/-- The nonempty menus permitted at budget j. -/
abbrev GlobalMenu (ι : Type*) (j : ℕ) := {T : Finset ι // T.Nonempty ∧ T.card ≤ j}

variable {X : Type*} [PseudoMetricSpace X] {ι κ : Type*} {j : ℕ}

/-- The supremum may be infinite, even for a single one-dimensional output. -/
noncomputable def globalMenuErr (S : ι → Set X) (T : GlobalMenu ι j) : ℝ≥0∞ :=
  ⨆ x : X, ENNReal.ofReal (menuPointErr S T.1 T.2.1 x)

/-- Optimal full-space worst error. With no admissible menu the infimum is ∞. -/
noncomputable def globalW (S : ι → Set X) (j : ℕ) : ℝ≥0∞ :=
  ⨅ T : GlobalMenu ι j, globalMenuErr S T

theorem globalMenuErr_le_iff (S : ι → Set X) (T : GlobalMenu ι j) {δ : ℝ} (hδ : 0 ≤ δ) :
    globalMenuErr S T ≤ ENNReal.ofReal δ ↔
      ∀ x, ∃ c ∈ T.1, strategyErr S c x ≤ δ := by
  rw [globalMenuErr, iSup_le_iff]
  simp only [ENNReal.ofReal_le_ofReal_iff hδ, menuPointErr, Finset.inf'_le_iff]

theorem globalMenuErr_eq_top_iff (S : ι → Set X) (T : GlobalMenu ι j) :
    globalMenuErr S T = ∞ ↔ ¬ BddAbove (Set.range (menuPointErr S T.1 T.2.1)) := by
  constructor
  · rintro h ⟨M,hM⟩
    have hu : globalMenuErr S T ≤ ENNReal.ofReal M :=
      iSup_le fun x => ENNReal.ofReal_le_ofReal (hM (Set.mem_range_self x))
    exact ENNReal.ofReal_lt_top.not_ge (h ▸ hu)
  · contrapose!
    intro h
    refine ⟨(globalMenuErr S T).toReal, ?_⟩
    rintro _ ⟨x,rfl⟩
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [ENNReal.ofReal_toReal h]
    exact le_iSup (fun x => ENNReal.ofReal (menuPointErr S T.1 T.2.1 x)) x

/-- Each upstairs output is contained in a downstairs output after closure.
The comparison allows an infinite upstairs family and an infinite error. -/
theorem globalW_le_of_domination (A : ι → Set X) (B : κ → Set X)
    (hA : ∀ i, (A i).Nonempty)
    (hAB : ∀ i, ∃ k, closedAttainable A i ⊆ closedAttainable B k) (j : ℕ) :
    globalW B j ≤ globalW A j := by
  classical
  choose f hf using hAB
  refine le_iInf fun T => ?_
  let U : GlobalMenu κ j :=
    ⟨T.1.image f,T.2.1.image f,Finset.card_image_le.trans T.2.2⟩
  refine iInf_le_of_le U (iSup_mono fun x => ENNReal.ofReal_le_ofReal ?_)
  refine Finset.le_inf' _ _ fun i hi => ?_
  have hm : f i ∈ U.1 := Finset.mem_image_of_mem f hi
  exact (Finset.inf'_le (f := fun k => strategyErr B k x) hm).trans
    (Metric.infDist_le_infDist_of_subset (hf i) (hA i).closure)

section FiniteFamily

variable [Finite ι] [Nonempty ι]

/-- A finite menu family attains its infimum even for an unbounded target space. -/
theorem exists_attaining_global_menu (S : ι → Set X) (hj : 1 ≤ j) :
    ∃ T : GlobalMenu ι j, globalMenuErr S T = globalW S j := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : Nonempty (GlobalMenu ι j) :=
    ⟨⟨{i},Finset.singleton_nonempty _,by simpa only [Finset.card_singleton] using hj⟩⟩
  obtain ⟨T,hT⟩ := Finite.exists_min (fun T : GlobalMenu ι j => globalMenuErr S T)
  exact ⟨T,le_antisymm (le_iInf hT) (iInf_le _ T)⟩

theorem globalW_le_iff_cover (S : ι → Set X) (hj : 1 ≤ j) {δ : ℝ} (hδ : 0 ≤ δ) :
    globalW S j ≤ ENNReal.ofReal δ ↔
      ∃ T : GlobalMenu ι j, ∀ x, ∃ c ∈ T.1, strategyErr S c x ≤ δ := by
  constructor
  · intro h
    obtain ⟨T,hT⟩ := exists_attaining_global_menu S hj
    exact ⟨T,(globalMenuErr_le_iff S T hδ).mp (hT.trans_le h)⟩
  · rintro ⟨T,hT⟩
    exact iInf_le_of_le T ((globalMenuErr_le_iff S T hδ).mpr hT)

/-- If every admissible menu fails somewhere, one finite ball already
contains a counterexample for each menu. This keeps a single menu for
all targets even when the tests on different balls use different menus. -/
theorem globalW_le_iff_all_balls [ProperSpace X] (S : ι → Set X) (o : X)
    (hj : 1 ≤ j) {δ : ℝ} (hδ : 0 ≤ δ) :
    globalW S j ≤ ENNReal.ofReal δ ↔
      ∀ R : ℝ, 0 < R → W S (Metric.closedBall o R) j ≤ δ := by
  rw [globalW_le_iff_cover S hj hδ]
  constructor
  · rintro ⟨T,hT⟩ R hR
    rw [W_le_iff_closed_nbhd_cover S (isCompact_closedBall _ _)
      ⟨o,Metric.mem_closedBall_self hR.le⟩ hj δ]
    refine ⟨T.1,T.2.1,T.2.2,fun x _ => ?_⟩
    obtain ⟨c,hc,hx⟩ := hT x
    exact Set.mem_iUnion₂.mpr ⟨c,hc,hx⟩
  · intro hall
    by_contra! h
    choose bad hbad using h
    obtain ⟨M,hM⟩ := Finite.exists_le (fun T => dist (bad T) o)
    let R := max M 1
    have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
    obtain ⟨T,hT,hcard,hcov⟩ := (W_le_iff_closed_nbhd_cover S (isCompact_closedBall _ _)
      ⟨o,Metric.mem_closedBall_self hR.le⟩ hj δ).mp (hall R hR)
    let U : GlobalMenu ι j := ⟨T,hT,hcard⟩
    have hx : bad U ∈ Metric.closedBall o R :=
      Metric.mem_closedBall.mpr ((hM U).trans (le_max_left _ _))
    obtain ⟨c,hc,he⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact (hbad U c hc).not_ge he

/-- Exhaustion by balls is valid also when the supremum is infinite. -/
theorem globalW_eq_iSup_balls [ProperSpace X] (S : ι → Set X) (o : X) (hj : 1 ≤ j) :
    globalW S j = ⨆ R : {r : ℝ // 0 < r}, ENNReal.ofReal (W S (Metric.closedBall o R.1) j) := by
  let E := ⨆ R : {r : ℝ // 0 < r}, ENNReal.ofReal (W S (Metric.closedBall o R.1) j)
  have h (δ : ℝ) (hδ : 0 ≤ δ) :
      globalW S j ≤ ENNReal.ofReal δ ↔ E ≤ ENNReal.ofReal δ := by
    rw [globalW_le_iff_all_balls S o hj hδ]
    simp only [E,iSup_le_iff,ENNReal.ofReal_le_ofReal_iff hδ,Subtype.forall]
  apply le_antisymm
  · by_cases he : E = ∞
    · exact le_top.trans_eq he.symm
    have hu := (h E.toReal ENNReal.toReal_nonneg).mpr (ENNReal.ofReal_toReal he).ge
    rwa [ENNReal.ofReal_toReal he] at hu
  · by_cases hg : globalW S j = ∞
    · rw [hg]; exact le_top
    have hu := (h (globalW S j).toReal ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal hg).ge
    rwa [ENNReal.ofReal_toReal hg] at hu

end FiniteFamily

end StructureCompetition.MatrixPolynomial
