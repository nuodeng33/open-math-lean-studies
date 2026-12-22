module

public import StructureCompetition.MatrixPolynomial.LeadingSign
public import StructureCompetition.MatrixPolynomial.GlobalLine

/-!
# Scalar covers for either leading sign

Use the closure of the actual image of each open branch under the
original polynomial. The covering predicate is in the original output
coordinates and is invariant under the simultaneous sign change.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial.OddRealPoly

open Set

variable (P : OddRealPoly) {δ R y : ℝ}

/-- Input branches are separated by the strict turning points of P,
as characterized by `cut_iff`. -/
abbrev Letter := Fin (P.positive.numExtr + 1)

noncomputable def branchImage (i : P.Letter) : Set ℝ :=
  P.p.eval '' P.positive.openInterval i

noncomputable def branchClosure (i : P.Letter) : Set ℝ := closure (P.branchImage i)

/-- Original intervals enlarged by δ on both sides. -/
def Covers (δ : ℝ) (S : Set ℝ) (T : Finset P.Letter) : Prop :=
  ∀ y ∈ S, ∃ i ∈ T, ∃ z ∈ P.branchClosure i, dist z y ≤ δ

noncomputable def coverCount (δ : ℝ) (S : Set ℝ) : ℕ :=
  sInf {m : ℕ | ∃ T : Finset P.Letter, T.card = m ∧ P.Covers δ S T}

noncomputable abbrev tau := P.coverCount 0 univ

theorem branchImage_eq (i : P.Letter) :
    P.branchImage i = P.scalarSign '' openRange P.positive i := by
  rw [branchImage, openRange, ← Set.image_comp]
  congr 1
  exact funext P.eval_eq

theorem branchClosure_eq (i : P.Letter) :
    P.branchClosure i = P.scalarSign '' (P.positive.closedRange i).toSet := by
  rw [branchClosure, branchImage_eq, ← closure_openRange_eq]
  exact (P.scalarSign.toHomeomorph.image_closure _).symm

theorem branch_band_iff (i : P.Letter) (hδ : 0 ≤ δ) (y : ℝ) :
    (∃ z ∈ P.branchClosure i, dist z (P.scalarSign y) ≤ δ) ↔
      y ∈ (enlargedRanges P.positive δ hδ i).toSet := by
  rw [branchClosure_eq]
  let I := P.positive.closedRange i
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
    rw [P.scalarSign.dist_eq,Real.dist_eq,abs_le] at he
    have hh : I.lo ≤ (z:EReal) ∧ (z:EReal) ≤ I.hi := hz
    apply (ClosedInterval.mem_enlarge_iff hδ).mpr
    exact ⟨hh.1.trans (EReal.coe_le_coe_iff.mpr (by linarith)),
      (EReal.coe_le_coe_iff.mpr (by linarith)).trans hh.2⟩
  · intro hy
    refine ⟨_,Set.mem_image_of_mem _ (I.clip_mem y),?_⟩
    rw [P.scalarSign.dist_eq,Real.dist_eq]
    exact I.abs_clip_sub_le hδ hy

theorem covers_iff (hδ : 0 ≤ δ) (S : Set ℝ) (T : Finset P.Letter) :
    P.Covers δ (P.scalarSign '' S) T ↔ IsIntervalCover (enlargedRanges P.positive δ hδ) S T := by
  constructor
  · intro h y hy
    obtain ⟨i,hi,he⟩ := h (P.scalarSign y) (mem_image_of_mem _ hy)
    exact Set.mem_iUnion₂.mpr ⟨i,hi,(P.branch_band_iff i hδ y).mp he⟩
  · rintro h _ ⟨y,hy,rfl⟩
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (h hy)
    exact ⟨i,hi,(P.branch_band_iff i hδ y).mpr he⟩

theorem coverCount_image (hδ : 0 ≤ δ) (S : Set ℝ) :
    P.coverCount δ (P.scalarSign '' S) = minCoverCount (enlargedRanges P.positive δ hδ) S := by
  unfold coverCount minCoverCount
  simp only [P.covers_iff hδ]

theorem coverCount_global (hδ : 0 ≤ δ) :
    P.coverCount δ univ = tauGlobal P.positive δ hδ := by
  have he := P.coverCount_image hδ univ
  rw [Set.image_univ, P.scalarSign.surjective.range_eq] at he
  exact he

theorem coverCount_ball (R : ℝ) (hδ : 0 ≤ δ) :
    P.coverCount δ (Icc (-R) R) = tauBall P.positive R δ hδ := by
  have h0 : P.scalarSign 0 = 0 := by rw [scalarSign_apply]; simp
  have he : P.scalarSign '' Icc (-R) R = Icc (-R) R := by
    have hball : Icc (-R) R = Metric.closedBall (0:ℝ) R := by
      ext y
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
      rfl
    rw [hball,P.scalarSign.image_closedBall,h0]
  exact he ▸ P.coverCount_image hδ (Icc (-R) R)

theorem tau_eq : P.tau = P.positive.tau :=
  (P.coverCount_global (δ := 0) le_rfl).trans (tauGlobal_zero P.positive)

theorem tau_le_degree : P.tau ≤ (P.p.natDegree+1)/2 := by
  rw [P.tau_eq, ← P.positive_degree]
  exact P.positive.tau_le_half_deg_succ

end StructureCompetition.MatrixPolynomial.OddRealPoly
