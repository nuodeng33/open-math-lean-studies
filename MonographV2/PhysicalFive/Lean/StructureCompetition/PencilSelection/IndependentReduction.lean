module

public import StructureCompetition.PencilSelection.IndependentTargets

/-!
# It suffices to test actual outputs with independent coefficients

SEVEN-FLAG.md §1. The real semialgebraic image is conull when
dense, and independent coefficient vectors are conull in the
ambient space. Only their intersection is used to pass from
full vanishing error to marked vanishing error.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory

def IndependentSeven : Prop :=
  ∀ (V : Reg) (p : ℝ[X]), Program initial 7 V → p ∈ V → p.natDegree = 44 →
    AlgebraicIndependent ℚ (fun i : Fin 45 => p.coeff i.val) → coefficients p ∈ closure markedImage

theorem IndependentSeven.transfer (h : IndependentSeven) (hf : fullError = 0) :
    chartError = 0 := by
  have ha : ∀ᵐ x ∂(volume : Measure Target44), x.val ∈ closure markedImage := by
    filter_upwards [full_zero_ae hf,independent_ae] with x hx hi
    obtain ⟨p,hd,⟨V,hV,hp⟩,he⟩ := hx
    have ht : targetPoly x = p := by
      rw [targetPoly,← he,unpack_coefficients (hd.trans_le (by decide : 44 ≤ 64))]
    unfold targetData at hi
    rw [ht] at hi
    rw [← he]
    exact h V p hV hp hd hi
  have hd := Measure.dense_of_ae ha
  have hm : IsClosed {x : Target44 | x.val ∈ closure markedImage} :=
    isClosed_closure.preimage continuous_subtypeVal
  obtain ⟨v,hv⟩ := chart_greatest.1
  change markedCost (asVector v) = chartError at hv
  rw [← hv,markedCost,Metric.infDist_closure]
  exact (Metric.mem_closure_iff_infDist_zero marked_nonempty).mp (hm.closure_subset (hd v.val))

theorem IndependentSeven.price_iff (hc : IndependentSeven) {R : RawPencil → Prop}
    (hr : ∀ Q, GuardedMarks Q → R Q) : fullError = 0 ↔ worstPrice R = 0 :=
  ⟨fun h => (chart_price_iff hr).mp (hc.transfer h),zero_price_implies_full R⟩

end
end StructureCompetition.PencilSelection
