import SecondFiniteBiChartScalarModel

namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def secondChartCut (A B:Bool) (j:ℕ):Bool :=
  (!A && ([10,15,18,22,26,30,34,38]:List ℕ).contains j) ||
  (!B && ([11,14,19,21,25,29,33,37]:List ℕ).contains j) ||
  ((!A || !B) && ([12,16,23,27,31,35,39]:List ℕ).contains j)

def secondChartMask (A B:Bool) (z:ℕ→E) (j:ℕ):E :=
  if secondChartCut A B j then 0 else z j

def secondLabelMask (A B:Bool) (y:Fin 31→E) (j:Fin 31):E :=
  if (!A && j.val/2%2==1) || (!B && j.val%2==1) then 0 else y j

def secondChartLift (A B:Bool) (y:Fin 31→E) (u:Fin 10→E) (xp up:E):ℕ→E :=
  let u' : Fin 10→E := fun j =>
    if j=0 then u 0+algebraMap ℚ E (3/8)*(y 30-secondLabelMask A B y 30)
    else if j=1 then u 1+algebraMap ℚ E (3/8)*(y 29-secondLabelMask A B y 29)
    else u j
  biChartAssignment y u' xp up

theorem secondChartLift_full_labels (A B:Bool) (y:Fin 31→E) (u:Fin 10→E) (xp up:E):
    biScalarLabels (secondChartLift A B y u xp up)=y:=by
  unfold secondChartLift
  exact biChartAssignment_labels _ _ _ _

/-- Prove the whole chart assignment identity once, rather than unfolding
the much larger label/field vectors 124 separate times. -/
theorem secondChartLift_mask_assignment (A B:Bool) (y:Fin 31→E) (u:Fin 10→E) (xp up:E):
    secondChartMask A B (secondChartLift A B y u xp up)=
      biChartAssignment (secondLabelMask A B y) u xp up:=by
  funext j
  by_cases hj:j<43
  · have hfin : ∀ k : Fin 43,
        secondChartMask A B (secondChartLift A B y u xp up) k.val =
          biChartAssignment (secondLabelMask A B y) u xp up k.val := by
      intro k
      fin_cases k <;> cases A <;> cases B <;>
        simp [secondChartMask,secondChartCut,secondChartLift,biChartAssignment,secondLabelMask]
    exact hfin ⟨j,hj⟩
  · obtain ⟨l,hl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt hj)
    rw [hl,Nat.add_comm 43 l]
    simp [secondChartMask,secondChartLift,biChartAssignment]

theorem secondChartLift_mask_labels (A B:Bool) (y:Fin 31→E) (u:Fin 10→E) (xp up:E):
    biScalarLabels (secondChartMask A B (secondChartLift A B y u xp up))=secondLabelMask A B y:=by
  rw [secondChartLift_mask_assignment]
  exact biChartAssignment_labels _ _ _ _

theorem secondChartLift_mask_fields (A B:Bool) (y:Fin 31→E) (u:Fin 10→E) (xp up:E):
    biScalarFields (secondChartMask A B (secondChartLift A B y u xp up))=u:=by
  rw [secondChartLift_mask_assignment]
  exact biChartAssignment_fields _ _ _ _

#print axioms secondChartLift_full_labels
#print axioms secondChartLift_mask_labels
#print axioms secondChartLift_mask_fields
end
end MultiplicationBudget.BReflection.Semilinear
