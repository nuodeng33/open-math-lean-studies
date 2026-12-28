module

public import StructureCompetition.Physical45.ActualCorrection
public import StructureCompetition.Physical45.StrictRoots

/-! Uniform ordinary raw bounds on a compact set of legal charts. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

def upperActual (y : Center) (P : Ambient) (r : ℝ) (z : Marks45.Chart) :=
  taylor (Center.undoTime P r) (F y.t (C (y.scale P r)*X) z)

def Uses (y : Center) (P : Ambient) (r : ℝ) (z : Marks45.Chart) (A : ℝ) :=
  Seven A (y.raw P r) (upperActual y P r z) (y.lowerActual P r z)

theorem uniform_raw (y : Center) (B : ℝ) {K : Set Marks45.Chart} (hk : IsCompact K)
    (hs : ∀ x ∈ K, Strict x) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : Ambient) (r : ℝ), y.Good P r B → r ≠ 0 →
      ∀ z ∈ K, y.isRoot P r z → Uses y P r z A := by
  let D := ↥(Metric.closedBall (0 : DataBound) B) × ↥K
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let a : D → DataBound := fun x => x.1.val
  let z : D → Marks45.Chart := fun x => x.2.val
  have ha : Continuous a := continuous_subtypeVal.comp continuous_fst
  have hz : Continuous z := continuous_subtypeVal.comp continuous_snd
  have hb : Continuous (fun x => -(a x).2.2.2.1) := ha.snd.snd.snd.fst.neg
  have hτ : Continuous (fun x => scaleAt (a x)) := ha.snd.snd.snd.snd
  have hl : Continuous (fun x => (a x).2.1) := ha.snd.fst
  obtain ⟨A,hA,ok⟩ := seven_gates y hb hτ hz (fun x => hs _ x.2.property) hl
    (e := fun x => correction y (a x) (z x)) (fun _ h => h.correct y ha hz)
  refine ⟨A,hA,fun P r hg hr u hu eq => ?_⟩
  have hf : y.factors (P,r) ∈ Metric.closedBall (0 : DataBound) B := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hg.cap.le
  have hw := ok (⟨_,hf⟩,⟨_,hu⟩)
  change Seven A (restore y.t (C (y.scale P r)*X) u (correction y (y.factors (P,r)) u)
    (lead P r) (-(r*shift P r))) (upperActual y P r u) (y.lowerActual P r u) at hw
  rw [correction_exact y hg hr eq,y.actual_restore hg.leading u] at hw
  exact hw

end
end StructureCompetition.Physical45.Weights
