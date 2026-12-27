import SevenCellRecurrenceActual
namespace ChapterSixVolume
noncomputable section

/-- For each original row, a conservative ordinary success, an anchored
success and its exact integer mixture weight. -/
def rowOrd (n k : ℕ) (r : ℕ×ℕ×ℕ) : ℝ :=
  sectionLower (scaleNat U (rad n k r.1)) (scaleNat U (r.2.1+(k+1)*r.2.2))
def rowAnchor (n k : ℕ) (r : ℕ×ℕ×ℕ) : ℝ :=
  ((44-r.1:ℕ):ℝ)*anchorLower (scaleNat U (rad n k r.1)) (scaleNat U (r.2.1+(k+1)*r.2.2))

def ordinaryProduct (n k : ℕ) : List (ℕ×ℕ×ℕ) → ℝ
  | [] => 1
  | r::rs => rowOrd n k r * ordinaryProduct n k rs

def weightedSingleAnchor (n k : ℕ) : List (ℕ×ℕ×ℕ) → ℝ
  | [] => 0
  | r::rs => rowAnchor n k r * ordinaryProduct n k rs + rowOrd n k r * weightedSingleAnchor n k rs

/-- The fold sums the terms with exactly one anchored coordinate, all
the remaining factors ordinary. No probabilistic independence is assumed. -/
theorem realStepRow_fold_exact (n k : ℕ) (rows : List (ℕ×ℕ×ℕ)) (a : ℝ×ℝ) :
    rows.foldl (realStepRow n k) a =
      (a.1*ordinaryProduct n k rows,
       a.2*ordinaryProduct n k rows+a.1*weightedSingleAnchor n k rows) := by
  induction rows generalizing a with
  | nil => simp [ordinaryProduct,weightedSingleAnchor]
  | cons r rs ih =>
    rcases r with ⟨j,s,t⟩
    simp only [List.foldl_cons,ih,ordinaryProduct,weightedSingleAnchor,realStepRow,rowOrd,rowAnchor]
    congr 1 <;> ring

/-- Real combinatorial meaning of the original arithmetic cell: the first
component lower bounds the ordinary product, and the second the original
weighted sum over all single-anchor choices. -/
theorem cellRaw_singleAnchor_lower (n m k : ℕ) :
    belowPair (cellRaw n m k)
      (ordinaryProduct n k (slots.map (rowData n m)),
       weightedSingleAnchor n k (slots.map (rowData n m))) := by
  have h := cellRaw_lower n m k
  rw [realStepRow_fold_exact] at h
  simpa only [one_mul,zero_mul,zero_add] using h

#print axioms realStepRow_fold_exact
#print axioms cellRaw_singleAnchor_lower
end
end ChapterSixVolume
