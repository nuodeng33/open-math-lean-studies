module

public import StructureCompetition.MatrixPolynomial.CoefficientExtrema

@[expose] public section

open scoped Topology Matrix.Norms.L2Operator
open Filter

namespace StructureCompetition.MatrixPolynomial


open Polynomial

variable {D r : ℕ}

/-- Test membership in a range enlarged by δ using only critical values.
Writing endpoints in ℝ keeps the two unbounded branches explicit. -/
def branchBand {k : ℕ} (v : Fin k → ℝ) (b : Fin (k+1)) (z δ : ℝ) : Prop :=
  if h0 : b.val = 0 then
    if h : 0 < k then z - δ ≤ v ⟨0,h⟩ else True
  else if h : b.val < k then
    let l := v ⟨b.val-1,by omega⟩
    let r := v ⟨b.val,h⟩
    (l ≤ z + δ ∨ r ≤ z + δ) ∧ (z - δ ≤ l ∨ z - δ ≤ r)
  else v ⟨k-1,by omega⟩ ≤ z + δ

noncomputable def criticalValues (P : OddPosLeadPoly) : Fin P.numExtr → ℝ :=
  fun i => P.p.eval (P.extrPt i)

theorem branchBand_iff (P : OddPosLeadPoly) (b : Fin (P.numExtr+1)) (z : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    branchBand (criticalValues P) b z δ ↔
      z ∈ (enlargedRanges P δ hδ b).toSet := by
  rw [enlargedRanges, ClosedInterval.mem_enlarge_iff hδ]
  unfold branchBand OddPosLeadPoly.closedRange
  split_ifs <;> simp only [criticalValues, min_le_iff, le_max_iff, EReal.coe_le_coe_iff,
    bot_le,le_top, true_and, and_true]

lemma branchBand_zero (P : OddPosLeadPoly) (b : Fin (P.numExtr+1)) (z : ℝ) :
    branchBand (criticalValues P) b z 0 ↔ z ∈ (P.closedRange b).toSet := by
  rw [branchBand_iff P b z le_rfl, enlargedRanges, ClosedInterval.mem_enlarge_iff,
    ClosedInterval.mem_toSet, add_zero,sub_zero]

lemma branchBand_cast {k l : ℕ} (h : k = l) (v : Fin l → ℝ) (b : Fin (k+1)) (z δ : ℝ) :
    branchBand (fun i : Fin k => v (i.cast h)) b z δ ↔
      branchBand v (b.cast (congrArg Nat.succ h)) z δ := by
  subst l; rfl

lemma isClosed_branchBand {k : ℕ} (b : Fin (k+1)) (z : ℝ) :
    IsClosed {t : (Fin k → ℝ) × ℝ | branchBand t.1 b z t.2} := by
  have hlo (i : Fin k) : IsClosed {t : (Fin k → ℝ) × ℝ | t.1 i ≤ z + t.2} :=
    isClosed_le ((continuous_apply _).comp continuous_fst) (continuous_const.add continuous_snd)
  have hhi (i : Fin k) : IsClosed {t : (Fin k → ℝ) × ℝ | z - t.2 ≤ t.1 i} :=
    isClosed_le (continuous_const.sub continuous_snd) ((continuous_apply _).comp continuous_fst)
  unfold branchBand
  split_ifs
  · exact hhi _
  · exact isClosed_univ
  · exact ((hlo _).union (hlo _)).inter ((hhi _).union (hhi _))
  · exact hlo _

/-- Excluded incidences remain excluded simultaneously for the same
finite list of scalar witnesses, even after a uniform enlargement. -/
theorem keep_exclusions {k l : ℕ} (v : Fin k → ℝ) (z : Fin l → ℝ) :
    ∃ V ∈ 𝓝 v, ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ V, ∀ b i,
      branchBand w b (z i) δ → branchBand v b (z i) 0 := by
  have hall : ∀ᶠ t in 𝓝 (v, (0 : ℝ)), ∀ b i,
      branchBand t.1 b (z i) t.2 → branchBand v b (z i) 0 := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun i => ?_
    by_cases h : branchBand v b (z i) 0
    · exact Eventually.of_forall fun _ _ => h
    · exact ((isClosed_branchBand b (z i)).isOpen_compl.eventually_mem
        (show (v,(0 : ℝ)) ∈ {t : (Fin k → ℝ) × ℝ | branchBand t.1 b (z i) t.2}ᶜ from h)).mono
          fun _ hx he => (hx he).elim
  obtain ⟨V,hv,W,hw,hs⟩ := mem_nhds_prod_iff.mp hall
  obtain ⟨δ,hδ,hδW⟩ := (show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d ∧ d ∈ W from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hw)).exists
  exact ⟨V,hv,δ,hδ,fun w hw => hs (show (w,δ) ∈ V ×ˢ W from ⟨hw,hδW⟩)⟩

lemma transfer_excluded_points (P Q : OddPosLeadPoly) {δ : ℝ} (hδ : 0 ≤ δ)
    {k : ℕ} (z : Fin k → ℝ) (h : P.numExtr = Q.numExtr)
    (hk : ∀ b i, branchBand (fun j : Fin P.numExtr => criticalValues Q (j.cast h))
      b (z i) δ → branchBand (criticalValues P) b (z i) 0) :
    ∀ (b : Fin (Q.numExtr+1)) (i : Fin k),
      z i ∈ (enlargedRanges Q δ hδ b).toSet →
      z i ∈ (P.closedRange (b.cast (congrArg Nat.succ h.symm))).toSet := by
  intro b i hi
  rw [← branchBand_zero]
  apply hk
  rw [branchBand_cast, branchBand_iff Q _ _ hδ]
  simpa only [Fin.cast_cast, Fin.cast_refl,id_eq] using hi

theorem tauBall_le_univ (P : OddPosLeadPoly) (R : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    tauBall P R δ hδ ≤ P.tau := by
  obtain ⟨T,ht,hcov⟩ := exists_minCover _ _ P.closedRange_covers_univ
  have hw : IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc (-R) R) T := by
    intro x _
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    exact Set.mem_iUnion₂.mpr ⟨i,hi,(P.closedRange i).subset_enlarge hδ hx⟩
  exact (minCoverCount_le_of_cover _ _ hw).trans_eq ht

lemma tau_lower_of_exclusions {k : ℕ} (P Q : OddPosLeadPoly) {δ R : ℝ} (hδ : 0 ≤ δ)
    (z : Fin k → ℝ) (h : P.numExtr = Q.numExtr)
    (hz : ∀ i, z i ∈ Set.Icc (-R) R)
    (hs : ∀ b i j, z i ∈ (P.closedRange b).toSet → z j ∈ (P.closedRange b).toSet → i = j)
    (he : ∀ b i, branchBand (fun j : Fin P.numExtr => criticalValues Q (j.cast h))
      b (z i) δ → branchBand (criticalValues P) b (z i) 0) :
    k ≤ tauBall Q R δ hδ := by
  have hcov : IsIntervalCover (enlargedRanges Q δ hδ) (Set.Icc (-R) R) Finset.univ :=
    (Set.subset_univ _).trans (enlargedRanges_cover_univ Q hδ)
  obtain ⟨T,ht,hT⟩ := exists_minCover _ _ hcov
  have hh := transfer_excluded_points P Q hδ z h he
  exact (card_ge_of_separated_witnesses _ _ z hz
    (fun b i j hi hj => hs _ i j (hh b i hi) (hh b j hj)) hT).trans_eq ht

theorem exists_witness_radius {k : ℕ} (z : Fin k → ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, z i ∈ Set.Icc (-R) R := by
  let s := ∑ i, |z i|
  have h : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨s+1,by linarith,fun i => abs_le.mp ?_⟩
  have hle : |z i| ≤ s := Finset.single_le_sum (f := fun a => |z a|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

end StructureCompetition.MatrixPolynomial
