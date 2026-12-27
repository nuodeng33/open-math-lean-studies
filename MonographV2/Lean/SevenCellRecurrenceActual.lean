import SevenArithmeticLink
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact real counterpart of one actual published integer row. -/
def realStepRow (n k : ℕ) (pg : ℝ×ℝ) (row : ℕ×ℕ×ℕ) : ℝ×ℝ :=
  let (j,s,t) := row
  let r := scaleNat U (rad n k j)
  let sh := scaleNat U (s+(k+1)*t)
  (pg.1*sectionLower r sh,
   pg.2*sectionLower r sh+((44-j:ℕ):ℝ)*anchorLower r sh*pg.1)

def belowPair (a : ℕ×ℕ) (b : ℝ×ℝ) : Prop :=
  scaleNat U a.1≤b.1 ∧ scaleNat U a.2≤b.2

/-- The exact integer fold bounds the real counterpart for every prefix,
including all 36 rows, not just separate one-row checks. -/
theorem fold_stepRow_lower (n k : ℕ) (rows : List (ℕ×ℕ×ℕ)) (a : ℕ×ℕ) (b : ℝ×ℝ)
    (h : belowPair a b) :
    belowPair (rows.foldl (stepRow n k) a) (rows.foldl (realStepRow n k) b) := by
  induction rows generalizing a b with
  | nil => exact h
  | cons row rows ih =>
    rcases row with ⟨j,s,t⟩
    simp only [List.foldl_cons]
    apply ih
    exact update_conservative j (rad n k j) (s+(k+1)*t) a b.1 b.2 h.1 h.2

/-- The arithmetic `cellRaw` is an unconditional conservative real
recurrence lower bound. Failure of the extra test gives the zero bound. -/
theorem cellRaw_lower (n m k : ℕ) :
    belowPair (cellRaw n m k) (((slots.map (rowData n m)).foldl (realStepRow n k) (1,0))) := by
  unfold cellRaw
  apply fold_stepRow_lower
  constructor <;> norm_num [scaleNat,U]

#print axioms fold_stepRow_lower
#print axioms cellRaw_lower
end
end ChapterSixVolume
