import RawMain
import Mathlib.Order.Interval.Set.Infinite
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

def fullDegree (m : ℕ) : Set (RawWeights m) :=
  {z | rawMap m z (Fin.last (2^m)) ≠ 0}

theorem fullDegree_open (m : ℕ) : IsOpen (fullDegree m) := by
  exact isOpen_ne.preimage ((continuous_apply _).comp (continuous_rawMap m))

theorem power_feasible (m : ℕ) : Feasible m (X ^ (2^m) : Poly) := by
  induction m with
  | zero => exact ⟨_,Built.start,by simpa using Built.start.x_mem⟩
  | succ m ih =>
    obtain ⟨S,hS,hp⟩ := ih
    refine ⟨_,hS.gate hp hp,?_⟩
    rw [pow_succ 2 m,pow_mul,pow_two]
    exact made _ _ _

theorem fullDegree_witness (m : ℕ) : ∃ z : RawWeights m, rawMap m z (Fin.last (2^m)) = 1 := by
  obtain ⟨z,hz⟩ := rawPoly_complete (power_feasible m)
  refine ⟨z,?_⟩
  simp [rawMap,hz]

def rawSegment {m : ℕ} (z w : RawWeights m) (t : ℝ) : RawWeights m :=
  fun i => z i + t*(w i-z i)

lemma continuous_rawSegment {m : ℕ} (z w : RawWeights m) : Continuous (rawSegment z w) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_id.mul continuous_const)

lemma rawSegment_zero {m : ℕ} (z w : RawWeights m) : rawSegment z w 0 = z := by
  funext i; simp [rawSegment]

lemma rawSegment_one {m : ℕ} (z w : RawWeights m) : rawSegment z w 1 = w := by
  funext i; simp [rawSegment]

def rawSegmentPoly {m : ℕ} (z w : RawWeights m) : Polynomial (Polynomial ℝ) :=
  readout X (fun j i => C (C (slots m z j i) + X * C (slots m w j i - slots m z j i))) m

lemma rawSegmentPoly_eval {m : ℕ} (z w : RawWeights m) (t : ℝ) :
    (rawSegmentPoly z w).map (evalRingHom t) = rawPoly m (rawSegment z w t) := by
  change mapRingHom (evalRingHom t) (readout X _ m) = _
  rw [readout_map]
  have hw : (fun j i => mapRingHom (evalRingHom t)
      (C (C (slots m z j i) + X * C (slots m w j i - slots m z j i)) : Polynomial (Polynomial ℝ))) =
      weights (slots m (rawSegment z w t)) := by
    funext j i
    simp only [coe_mapRingHom,map_C,weights,row]
    unfold slots
    split <;> simp [rawSegment]
  rw [hw]
  simp [rawPoly]

lemma rawSegmentCoeff_eval {m : ℕ} (z w : RawWeights m) (t : ℝ) (i : Fin (2^m+1)) :
    ((rawSegmentPoly z w).coeff i).eval t = rawMap m (rawSegment z w t) i := by
  change (evalRingHom t) ((rawSegmentPoly z w).coeff i) = _
  rw [← Polynomial.coeff_map,rawSegmentPoly_eval]
  rfl

theorem nonroot_dense (q : Poly) (hq : q ≠ 0) : Dense {t : ℝ | q.eval t ≠ 0} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hi : (Ioo (x-ε) (x+ε) : Set ℝ).Infinite := Ioo_infinite (by linarith)
  have hf := finite_setOfPred_isRoot hq
  obtain ⟨t,ht⟩ := (hi.sdiff hf).nonempty
  refine ⟨t,ht.2,?_⟩
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [ht.1.2],by linarith [ht.1.1]⟩

/-- Actual nonzero leading coefficient sources are open and dense, by a
univariate interpolation through a repeated-square full-degree witness. -/
theorem fullDegree_dense (m : ℕ) : Dense (fullDegree m) := by
  intro z
  obtain ⟨w,hw⟩ := fullDegree_witness m
  let q : Poly := (rawSegmentPoly z w).coeff (2^m)
  have hq : q ≠ 0 := by
    intro h0
    have he := rawSegmentCoeff_eval z w 1 (Fin.last (2^m))
    change q.eval 1 = _ at he
    rw [rawSegment_one,hw,h0,eval_zero] at he
    norm_num at he
  have hz : (0 : ℝ) ∈ closure {t : ℝ | q.eval t ≠ 0} := nonroot_dense q hq 0
  have him := image_closure_subset_closure_image (continuous_rawSegment z w) (mem_image_of_mem _ hz)
  rw [rawSegment_zero] at him
  refine closure_mono ?_ him
  rintro u ⟨t,ht,rfl⟩
  change rawMap m (rawSegment z w t) (Fin.last (2^m)) ≠ 0
  rw [←rawSegmentCoeff_eval]
  exact ht

/-- Full closed output is the union of the two sign closures independently of cells. -/
theorem rawSign_union (m : ℕ) : outputClosure (rawMap m) = rawSignClosed m false ∪ rawSignClosed m true := by
  have hclosed : IsClosed (rawSignClosed m false ∪ rawSignClosed m true) := isClosed_closure.union isClosed_closure
  apply Subset.antisymm
  · apply closure_minimal _ hclosed
    rintro _ ⟨z,rfl⟩
    have hmem := image_closure_subset_closure_image (continuous_rawMap m) (mem_image_of_mem _ (fullDegree_dense m z))
    refine closure_minimal ?_ hclosed hmem
    rintro _ ⟨w,hw,rfl⟩
    change rawMap m w (Fin.last (2^m)) ≠ 0 at hw
    rcases lt_or_gt_of_ne hw with hneg|hpos
    · left
      apply subset_closure
      exact ⟨⟨w,rfl⟩,hneg⟩
    · right
      apply subset_closure
      exact ⟨⟨w,rfl⟩,hpos⟩
  · apply union_subset <;> exact closure_mono (fun _ h => h.1)

end
end MF01.General
