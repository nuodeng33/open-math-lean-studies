import KSFullClosure

namespace KSFull
open NineTable Finset

theorem metricSquare (i : V) : metric i ^ 2 = 1 := by
  unfold metric
  split <;> norm_num

theorem legTerm (i j : V) (a b c d : C) :
    metric j * both (leg j) (deriv2 (act i) (leg j)) a b c d =
       if i = j then -(both head (deriv2 (act i) head) a b c d) else 0 := by
  by_cases h : i = j
  · subst j
    simp only [both, legMove, ite_true, headMove]
    unfold metric
    split <;> ring
  · simp [both, legMove, h]

theorem omegaInvariant (i : V) (a b c d : C) :
    deriv4 (act i) (lift4 omega) a b c d = 0 := by
  rw [headSquare]
  simp only [legTerm, sum_ite_eq, mem_univ, ite_true, add_neg_cancel]

theorem invariant (i : V) (a b c d : C) :
    deriv4 (act i) (lift4 z) a b c d = 0 := by
  rw [closedDeriv,omegaInvariant]
  simp [both,lastMove]

/-- Efficient evaluation on the signed matrix columns. -/
def coord (a b c d : C) : ℤ :=
    square (mat complexUnit) a b c d +
    ((List.finRange 8).map fun i =>
      metric i * square (mat (applyAfter (gamma i) complexUnit)) a b c d).sum

def cost (a b c d : C) : ℤ :=
  -5632 * coord a b c d - 1536 * square (mat chiS) a b c d

theorem coordEq : lift4 omega = coord := by
  funext a b c d
  rw [sumOmega,coord,headEq,← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]
  simp only [legEq]

theorem costEq : lift4 z = cost := by
  funext a b c d
  have hz : lift4 z a b c d =
    -5632 * lift4 omega a b c d - 1536 * square last a b c d :=
    closedForm _ _ _ _
  rw [hz,coordEq,lastEq]
  rfl

set_option maxRecDepth 3000
set_option maxHeartbeats 2200000

theorem twistEntry : deriv4 sep (lift4 z) 9 21 22 23 = 33792 := by
  rw [costEq]
  decide +kernel

theorem twistOmega : deriv4 sep (lift4 omega) 9 21 22 23 = -6 := by
  rw [coordEq]
  decide +kernel

theorem calcBlock :
    lift4 z 20 21 22 23 = -33792 ∧
    lift4 z 8 9 22 23 = 0 ∧ lift4 z 9 11 21 23 = 0 ∧ lift4 z 9 10 21 22 = 0 := by
  rw [costEq]
  decide +kernel

theorem oldProbe :
     NineTable.signal (lift4 z 20 21 22 23) (lift4 z 8 9 22 23)
        (lift4 z 9 11 21 23) (lift4 z 9 10 21 22) = 33792 := by
  apply nonzeroProbe
  · rw [calcBlock.1,unitProbe]
  · simp [calcBlock.2.1]
  · simp [calcBlock.2.2.1]
  · simp [calcBlock.2.2.2]

theorem measured :
    deriv4 sep (lift4 z) 9 21 22 23 =
      NineTable.signal (lift4 z 20 21 22 23) (lift4 z 8 9 22 23)
        (lift4 z 9 11 21 23) (lift4 z 9 10 21 22) := by
  rw [oldProbe,twistEntry]

theorem packet :
    coeff0 = 4 * 2^8 * 29696 ∧
    (∀ a b, coeff2 a b = 0) ∧
    (∀ a b c d, coeff4 a b c d = 4096 * z a b c d) ∧
    (∀ i a b c d, deriv4 (act i) (lift4 z) a b c d = 0) ∧
    deriv4 sep (lift4 z) 9 21 22 23 = 33792 :=
  ⟨rank0,rank2,fun a b c d => by rw [integral,closedForm],invariant,measured.trans oldProbe⟩

end KSFull
