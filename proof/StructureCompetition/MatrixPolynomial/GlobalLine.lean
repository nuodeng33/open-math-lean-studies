module

public import StructureCompetition.MatrixPolynomial.GlobalMenu
public import StructureCompetition.MatrixPolynomial.CoefficientBands

/-! The full-line version of MATRIX-POLYNOMIAL §5, equation (4).
The count uses the enlarged original ranges on all of ℝ. -/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator

namespace StructureCompetition.MatrixPolynomial

/-- Minimum scalar cover of the whole line at tolerance δ. -/
noncomputable abbrev tauGlobal (P : OddPosLeadPoly) (δ : ℝ) (hδ : 0 ≤ δ) : ℕ :=
  minCoverCount (enlargedRanges P δ hδ) Set.univ

variable {δ : ℝ} {j n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

lemma tauGlobal_pos (P : OddPosLeadPoly) (hδ : 0 ≤ δ) : 0 < tauGlobal P δ hδ :=
  minCoverCount_pos_of_nonempty _ Set.univ_nonempty (enlargedRanges_cover_univ P hδ)

lemma tauBall_le_tauGlobal (P : OddPosLeadPoly) (R : ℝ) (hδ : 0 ≤ δ) :
    tauBall P R δ hδ ≤ tauGlobal P δ hδ := by
  obtain ⟨T,ht,hT⟩ := exists_minCover _ _ (enlargedRanges_cover_univ P hδ)
  exact (minCoverCount_le_of_cover _ _ (T := T) ((Set.subset_univ _).trans hT)).trans_eq ht

/-- The separating scalar witnesses for the enlarged ranges fit in
one bounded interval. All larger intervals already give the full count. -/
theorem tauGlobal_eventually_ball (P : OddPosLeadPoly) (hδ : 0 ≤ δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ L ≥ R, tauBall P L δ hδ = tauGlobal P δ hδ := by
  obtain ⟨z,-,hsep⟩ := greedy_witnesses_univ _ (enlargedRanges_cover_univ P hδ)
  obtain ⟨R,hR,hz⟩ := exists_witness_radius z
  refine ⟨R,hR,fun L hL => le_antisymm (tauBall_le_tauGlobal _ _ _) ?_⟩
  have hcov : IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc (-L) L) Finset.univ :=
    (Set.subset_univ _).trans (enlargedRanges_cover_univ P hδ)
  obtain ⟨T,ht,hT⟩ := exists_minCover _ _ hcov
  have he i := Set.Icc_subset_Icc (neg_le_neg hL) hL (hz i)
  exact (card_ge_of_separated_witnesses _ _ z he hsep hT).trans_eq ht

theorem tauGlobal_zero (P : OddPosLeadPoly) : tauGlobal P 0 le_rfl = P.tau := by
  obtain ⟨a,-,ha⟩ := tauGlobal_eventually_ball P le_rfl
  obtain ⟨b,-,hb⟩ := exists_threshold_radius P
  exact (ha (max a b) (le_max_left a b)).symm.trans (hb _ (le_max_right a b))

/-- A finite enlargement cannot convert a proper interval into the entire line. -/
theorem tauGlobal_eq_one_iff (P : OddPosLeadPoly) (hδ : 0 ≤ δ) :
    tauGlobal P δ hδ = 1 ↔ P.tau = 1 := by
  constructor
  · intro h
    obtain ⟨T,ht,hT⟩ := exists_minCover _ _ (enlargedRanges_cover_univ P hδ)
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (ht.trans h)
    have hmem (x : ℝ) : x ∈ (enlargedRanges P δ hδ i).toSet := by
      obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
      rwa [Finset.mem_singleton.mp hk] at hx
    have hc : IsIntervalCover P.closedRange Set.univ {i} := by
      intro x _
      have hl := (ClosedInterval.mem_enlarge_iff hδ |>.mp (hmem (x-δ))).1
      have hu := (ClosedInterval.mem_enlarge_iff hδ |>.mp (hmem (x+δ))).2
      rw [sub_add_cancel] at hl
      rw [add_sub_cancel_right] at hu
      exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self _,hl,hu⟩
    exact le_antisymm ((minCoverCount_le_of_cover _ _ hc).trans_eq (Finset.card_singleton _))
      P.tau_pos
  · intro h
    obtain ⟨R,-,he⟩ := tauGlobal_eventually_ball P hδ
    exact le_antisymm ((he R le_rfl).symm.trans_le ((tauBall_le_univ P R hδ).trans_eq h))
      (tauGlobal_pos P hδ)

/-- Sufficiently enlarging the two outer branches covers ℝ. -/
theorem exists_tauGlobal_le_two (P : OddPosLeadPoly) :
    ∃ δ : ℝ, ∃ hδ : 0 ≤ δ, tauGlobal P δ hδ ≤ 2 := by
  let δ := ∑ i, |criticalValues P i|
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb (i) : |criticalValues P i| ≤ δ :=
    Finset.single_le_sum (f := fun i => |criticalValues P i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  let l : Fin (P.numExtr+1) := 0
  let r := Fin.last P.numExtr
  have hc : IsIntervalCover (enlargedRanges P δ hδ) Set.univ {l,r} := by
    intro x _
    rcases le_total x 0 with hx|hx
    · refine Set.mem_iUnion₂.mpr ⟨l,Finset.mem_insert_self _ _,(branchBand_iff _ _ _ _).mp ?_⟩
      unfold branchBand
      rw [dite_eq_left (show l.val = 0 from rfl)]
      split
      · rename_i h
        exact (sub_le_sub_right hx δ).trans (by simpa using (abs_le.mp (hb ⟨0,h⟩)).1)
      · trivial
    · refine Set.mem_iUnion₂.mpr ⟨r,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        (branchBand_iff _ _ _ _).mp ?_⟩
      unfold branchBand
      simp only [r, Fin.val_last]
      split
      · rename_i h
        rw [dite_eq_right (by omega : ¬ 0 < P.numExtr)]
        trivial
      · rename_i h
        rw [dite_eq_right (lt_irrefl _)]
        exact (abs_le.mp (hb ⟨P.numExtr-1,by omega⟩)).2.trans (le_add_of_nonneg_left hx)
  refine ⟨δ,hδ,(minCoverCount_le_of_cover _ _ hc).trans ?_⟩
  exact (Finset.card_insert_le _ _).trans (by simp)

/-- Each individual distance to a component closure is attained. -/
theorem component_distance_attained (P : OddPosLeadPoly)
    (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)))
    (x : HermitianMat 𝕜 n) :
    ∃ y ∈ closedAttainable (compOutputs P) c, strategyErr (compOutputs P) c x = dist x y :=
  isClosed_closure.exists_infDist_eq_dist ((componentSet_nonempty _ c).image _).closure x

/-- Equation (4) on the full space, with no a priori bound on the error. -/
theorem globalW_le_iff (P : OddPosLeadPoly) (hδ : 0 ≤ δ) (hj : 1 ≤ j) :
    globalW (compOutputs (𝕜 := 𝕜) (n := n) P) j ≤ ENNReal.ofReal δ ↔
      Nat.choose (n + tauGlobal P δ hδ - 1) n ≤ j := by
  rw [globalW_le_iff_all_balls _ 0 hj hδ]
  constructor
  · intro h
    obtain ⟨R,hR,he⟩ := tauGlobal_eventually_ball P hδ
    rw [← he R le_rfl]
    exact (W_le_iff_ball P hR hδ hj).mp (h R hR)
  · intro h R hR
    rw [W_le_iff_ball P hR hδ hj]
    exact (Nat.choose_le_choose n (Nat.sub_le_sub_right
      (Nat.add_le_add_left (tauBall_le_tauGlobal P R hδ) n) 1)).trans h

/-- The exact threshold of the full-space problem is the original count. -/
theorem globalW_eq_zero_iff (P : OddPosLeadPoly) (hj : 1 ≤ j) :
    globalW (compOutputs (𝕜 := 𝕜) (n := n) P) j = 0 ↔
      Nat.choose (n + P.tau - 1) n ≤ j := by
  simpa only [tauGlobal_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] using
    globalW_le_iff (𝕜 := 𝕜) (n := n) P (δ := 0) le_rfl hj

/-- Among positive budgets, optimal error is infinite precisely for
budgets at most n when no single branch covers the line. -/
theorem globalW_eq_top_iff (P : OddPosLeadPoly) (hj : 1 ≤ j) :
    globalW (compOutputs (𝕜 := 𝕜) (n := n) P) j = ∞ ↔
      1 < P.tau ∧ j ≤ n := by
  let E := globalW (compOutputs (𝕜 := 𝕜) (n := n) P) j
  have hn : Nat.choose (n+2-1) n = n+1 := by
    rw [show n + 2 - 1 = n+1 by omega, Nat.choose_symm_add, Nat.choose_one_right]
  constructor
  · intro h
    have hbad (δ : ℝ) (hδ : 0 ≤ δ) : j < Nat.choose (n + tauGlobal P δ hδ - 1) n := by
      rw [← not_le, ← globalW_le_iff (𝕜 := 𝕜) P hδ hj, h]
      exact ENNReal.ofReal_lt_top.not_ge
    obtain ⟨δ,hδ,h2⟩ := exists_tauGlobal_le_two P
    have hlt := hbad δ hδ
    have hle := Nat.choose_le_choose n (Nat.sub_le_sub_right (Nat.add_le_add_left h2 n) 1)
    refine ⟨?_,by omega⟩
    by_contra! hc
    rw [(tauGlobal_eq_one_iff P hδ).mpr (le_antisymm hc P.tau_pos),
      Nat.add_sub_cancel, Nat.choose_self] at hlt
    omega
  · rintro ⟨hτ,hj'⟩
    by_contra h
    have hle : E ≤ ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal h).ge
    have hcount := (globalW_le_iff P ENNReal.toReal_nonneg hj).mp hle
    have h2 : 2 ≤ tauGlobal P E.toReal ENNReal.toReal_nonneg := by
      have hp := tauGlobal_pos P (δ := E.toReal) ENNReal.toReal_nonneg
      have he := (tauGlobal_eq_one_iff P (δ := E.toReal) ENNReal.toReal_nonneg).not.mpr hτ.ne'
      omega
    have hge := Nat.choose_le_choose n (Nat.sub_le_sub_right (Nat.add_le_add_left h2 n) 1)
    omega

end StructureCompetition.MatrixPolynomial
