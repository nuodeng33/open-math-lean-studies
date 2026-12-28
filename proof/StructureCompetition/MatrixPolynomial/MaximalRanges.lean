module

public import StructureCompetition.MatrixPolynomial.Main

/-!
# Ordered maximal scalar ranges (§2 of MATRIX-POLYNOMIAL.md)

The alphabet has one representative per *distinct* inclusion-maximal range.
All other ranges can be enlarged to a letter of this alphabet. Its size may
exceed the minimum cover number. The construction allows infinite endpoints.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

section ClosedInterval

/-- Containment recovers the two endpoint comparisons, even for half-lines. -/
theorem ClosedInterval.toSet_subset_iff {I J : ClosedInterval} :
    I.toSet ⊆ J.toSet ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := by
  constructor
  · intro h
    have hy := I.clip_mem 0
    constructor
    · by_contra! hlt
      obtain ⟨x, h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      have hx : min x (I.clip 0) ∈ I.toSet := by
        rcases le_total x (I.clip 0) with hle | hle
        · rw [min_eq_left hle]
          exact ⟨h₁.le, (EReal.coe_le_coe_iff.mpr hle).trans hy.2⟩
        · rwa [min_eq_right hle]
      exact h₂.not_ge ((h hx).1.trans (EReal.coe_le_coe_iff.mpr (min_le_left _ _)))
    · by_contra! hlt
      obtain ⟨x, h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      have hx : max x (I.clip 0) ∈ I.toSet := by
        rcases le_total (I.clip 0) x with hle | hle
        · rw [max_eq_left hle]
          exact ⟨hy.1.trans (EReal.coe_le_coe_iff.mpr hle), h₂.le⟩
        · rwa [max_eq_right hle]
      exact h₁.not_ge ((EReal.coe_le_coe_iff.mpr (le_max_left _ _)).trans (h hx).2)
  · rintro ⟨hlo, hhi⟩ _ hx
    exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

lemma ClosedInterval.clip_of_mem {I : ClosedInterval} {x : ℝ} (hx : x ∈ I.toSet) : I.clip x = x :=
  sub_eq_zero.mp (abs_nonpos_iff.mp
    (I.abs_clip_sub_le (δ := 0) le_rfl (I.subset_enlarge le_rfl hx)))

end ClosedInterval

section OddPosLeadPoly

/-- Distinct maximal ranges as sets, independent of branch multiplicities. -/
def OddPosLeadPoly.maximalScalarRanges (P : OddPosLeadPoly) : Set (Set ℝ) :=
  {S | Maximal (· ∈ Set.range (fun k => (P.closedRange k).toSet)) S}

lemma OddPosLeadPoly.mem_maximalScalarRanges_iff (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    (P.closedRange k).toSet ∈ P.maximalScalarRanges ↔
      ∀ j, (P.closedRange k).toSet ⊆ (P.closedRange j).toSet →
        (P.closedRange j).toSet ⊆ (P.closedRange k).toSet := by
  constructor
  · exact fun h j => h.2 ⟨j, rfl⟩
  · intro h
    refine ⟨⟨k, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact h j

lemma OddPosLeadPoly.exists_dominating_range (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    ∃ j, (P.closedRange j).toSet ∈ P.maximalScalarRanges ∧
      (P.closedRange k).toSet ⊆ (P.closedRange j).toSet := by
  obtain ⟨S, hs, hmax⟩ := (Set.finite_range (fun j => (P.closedRange j).toSet)).exists_le_maximal
    (a := (P.closedRange k).toSet) ⟨k, rfl⟩
  obtain ⟨j, rfl⟩ := hmax.1
  exact ⟨j, hmax, hs⟩

end OddPosLeadPoly

/-- A strictly ordered choice of representatives for the maximal scalar ranges. -/
structure MaximalAlphabet (P : OddPosLeadPoly) (m : ℕ) where
  letter : Fin m → Fin (P.numExtr + 1)
  lo : StrictMono fun i => (P.closedRange (letter i)).lo
  hi : StrictMono fun i => (P.closedRange (letter i)).hi
  maximal : ∀ i, (P.closedRange (letter i)).toSet ∈ P.maximalScalarRanges
  dominates : ∀ k, ∃ i, (P.closedRange k).toSet ⊆ (P.closedRange (letter i)).toSet

section MaximalAlphabet

variable {P : OddPosLeadPoly} {m : ℕ} (e : MaximalAlphabet P m)

lemma MaximalAlphabet.subset_iff {i j : Fin m} :
    (P.closedRange (e.letter i)).toSet ⊆ (P.closedRange (e.letter j)).toSet ↔ i = j := by
  rw [ClosedInterval.toSet_subset_iff]
  exact ⟨fun h => le_antisymm (e.hi.le_iff_le.mp h.2) (e.lo.le_iff_le.mp h.1),
    by rintro rfl; exact ⟨le_rfl, le_rfl⟩⟩

lemma MaximalAlphabet.ranges_eq : P.maximalScalarRanges =
    Set.range (fun i => (P.closedRange (e.letter i)).toSet) := by
  ext S
  constructor
  · intro hS
    obtain ⟨k, rfl⟩ := hS.1
    obtain ⟨i, hi⟩ := e.dominates k
    exact ⟨i, Set.Subset.antisymm (hS.2 ⟨e.letter i, rfl⟩ hi) hi⟩
  · rintro ⟨i, rfl⟩
    exact e.maximal i

include e in
theorem MaximalAlphabet.ncard : P.maximalScalarRanges.ncard = m := by
  rw [e.ranges_eq, Set.ncard_range_of_injective, Nat.card_fin]
  exact fun i j h => e.subset_iff.mp (Eq.subset h)

include e in
theorem MaximalAlphabet.tau_le : P.tau ≤ m := by
  let T := Finset.univ.image e.letter
  have hT : IsIntervalCover P.closedRange Set.univ T := by
    intro x hx
    obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp (P.closedRange_covers_univ hx)
    obtain ⟨i, hi⟩ := e.dominates k
    exact Set.mem_iUnion₂.mpr ⟨e.letter i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi hk⟩
  exact (minCoverCount_le_of_cover P.closedRange _ hT).trans
    (Finset.card_image_le.trans (by simp))

end MaximalAlphabet

/-- Order the left endpoints of maximal ranges. Ties identify the same range,
and a strict increase forces a strict increase of the right endpoint. -/
theorem OddPosLeadPoly.exists_maximalAlphabet (P : OddPosLeadPoly) :
    Nonempty (MaximalAlphabet P P.maximalScalarRanges.ncard) := by
  classical
  let S := Finset.univ.filter fun k => (P.closedRange k).toSet ∈ P.maximalScalarRanges
  let L := S.image fun k => (P.closedRange k).lo
  let l := L.orderEmbOfFin rfl
  have hL (i : Fin L.card) : ∃ k ∈ S, (P.closedRange k).lo = l i :=
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem L rfl i)
  choose e he hel using hL
  have hmax (i) : (P.closedRange (e i)).toSet ∈ P.maximalScalarRanges :=
    (Finset.mem_filter.mp (he i)).2
  have hlo : StrictMono (fun i => (P.closedRange (e i)).lo) := by
    intro i j hij
    dsimp only
    rw [hel, hel]
    exact l.strictMono hij
  have hhi : StrictMono (fun i => (P.closedRange (e i)).hi) := by
    intro i j hij
    have hlt := hlo hij
    by_contra! hle
    have hsub := (P.mem_maximalScalarRanges_iff _).mp (hmax j) (e i)
      (ClosedInterval.toSet_subset_iff.mpr ⟨hlt.le, hle⟩)
    exact hlt.not_ge (ClosedInterval.toSet_subset_iff.mp hsub).1
  have hdom (k) : ∃ i, (P.closedRange k).toSet ⊆ (P.closedRange (e i)).toSet := by
    obtain ⟨j, hj, hkj⟩ := P.exists_dominating_range k
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hl : (P.closedRange j).lo ∈ Set.range l := by
      rw [show Set.range l = ↑L from Finset.range_orderEmbOfFin L rfl]
      exact Finset.mem_image_of_mem (fun k => (P.closedRange k).lo) hjS
    obtain ⟨i, hi⟩ := hl
    have heq := (hel i).trans hi
    refine ⟨i, hkj.trans ?_⟩
    rcases le_total (P.closedRange j).hi (P.closedRange (e i)).hi with h | h
    · exact ClosedInterval.toSet_subset_iff.mpr ⟨heq.le, h⟩
    · exact (P.mem_maximalScalarRanges_iff _).mp (hmax i) j
        (ClosedInterval.toSet_subset_iff.mpr ⟨heq.ge, h⟩)
  let E : MaximalAlphabet P L.card := ⟨e, hlo, hhi, hmax, hdom⟩
  rw [E.ncard]
  exact ⟨E⟩

theorem OddPosLeadPoly.tau_le_maximalScalarRanges (P : OddPosLeadPoly) :
    P.tau ≤ P.maximalScalarRanges.ncard :=
  P.exists_maximalAlphabet.some.tau_le

end StructureCompetition.MatrixPolynomial
