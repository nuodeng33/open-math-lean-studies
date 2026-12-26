module
public import SignCompetition.ArtificialCurves
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Topology SignBudget StructureCompetition
namespace SignCompetition.Zero
local instance : NeZero (Pencil.width 0) := ⟨by decide⟩

theorem artificial_curve_crossing :
    (∀ δ∈Ioo (0:ℝ) (1/2),rightCurve δ < leftCurve δ) ∧
    leftCurve (1/2)=1/3 ∧ rightCurve (1/2)=1/3 ∧
    (∀ δ∈Ioo (1/2:ℝ) 1,leftCurve δ < rightCurve δ) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro δ hδ
    unfold leftCurve rightCurve
    rw [ite_eq_left hδ.2.le,ite_eq_left hδ.2]
    apply (div_lt_iff₀ (by linarith [hδ.1] : 0<1+δ)).mpr
    nlinarith only [mul_pos hδ.1 (by linarith[hδ.2] : 0<1-2*δ)]
  · norm_num [leftCurve]
  · norm_num [rightCurve]
  · intro δ hδ
    unfold leftCurve rightCurve
    rw [ite_eq_right (not_le_of_gt hδ.1),ite_eq_right (not_lt_of_ge hδ.1.le)]
    exact (div_lt_iff₀ (by linarith [hδ.1] : 0<1+δ)).mpr (by linarith [hδ.1])

def twoGaps : Set ℝ := {1/4,3/4}
private lemma twoGaps_valid : Gaps twoGaps := by
  refine ⟨⟨1/4,by simp [twoGaps]⟩,?_⟩
  intro δ hδ
  rcases (show δ=1/4∨δ=3/4 by simpa [twoGaps] using hδ) with rfl|rfl <;> norm_num
private lemma twoGaps_inf : sInf twoGaps=1/4 := by
  apply IsLeast.csInf_eq
  refine ⟨by simp [twoGaps],?_⟩
  intro δ hδ
  rcases (show δ=1/4∨δ=3/4 by simpa [twoGaps] using hδ) with rfl|rfl <;> norm_num

/-- The original two-gap minimax, allowing one actual program from the selected
branch. Both the right component and the full original model give 3/5. -/
theorem artificial_two_gap_minimax {l r:Branch artificial}
    (hL:componentSet (finiteOutput 0 0 ∘ artificial) l=artificialLeft)
    (hR:componentSet (finiteOutput 0 0 ∘ artificial) r=artificialRight) :
    sInf (fixedBounds twoGaps (branchWeights artificial l))=2/3 ∧
    sInf (fixedBounds twoGaps (branchWeights artificial r))=3/5 ∧
    sInf (fixedBounds twoGaps (univ:Set (Params 0)))=3/5 := by
  have h := artificial_full_curves hL hR (1/4) (by norm_num)
  have hL' : value (branchWeights artificial l) (1/4)=2/3 := by
    rw [h.1];norm_num [leftCurve]
  have hR' : value (branchWeights artificial r) (1/4)=3/5 := by
    rw [h.2];norm_num [rightCurve]
  refine ⟨?_,?_,?_⟩
  · rw [minimax twoGaps_valid (branch_nonempty _ _),worst_gap twoGaps_valid (branch_nonempty _ _),twoGaps_inf,hL']
  · rw [minimax twoGaps_valid (branch_nonempty _ _),worst_gap twoGaps_valid (branch_nonempty _ _),twoGaps_inf,hR']
  · rw [minimax twoGaps_valid univ_nonempty,worst_gap twoGaps_valid univ_nonempty,twoGaps_inf,value_univ,error (by norm_num : (0:ℝ)<1/4) (by norm_num)]
    norm_num

/-- Complete original §7.4: both actual components, full error curves,
strict winner on either side, common unattained crossing and true two-gap minimax. -/
theorem artificial_section74 :
    ∃ l r:Branch artificial,l≠r ∧ (∀ c:Branch artificial,c=l∨c=r) ∧
      (∀ δ∈Ioo (0:ℝ) 1,value (branchWeights artificial l) δ=leftCurve δ ∧
        value (branchWeights artificial r) δ=rightCurve δ) ∧
      (∀ δ∈Ioo (0:ℝ) (1/2),value (branchWeights artificial r) δ<value (branchWeights artificial l) δ) ∧
      (∀ δ∈Ioo (1/2:ℝ) 1,value (branchWeights artificial l) δ<value (branchWeights artificial r) δ) ∧
      (∀ c:Branch artificial,value (branchWeights artificial c) (1/2)=1/3 ∧
        ¬∃ z∈branchWeights artificial c,Fits (program 0 z) (1/2) (1/3)) ∧
      sInf (fixedBounds twoGaps (branchWeights artificial l))=2/3 ∧
      sInf (fixedBounds twoGaps (branchWeights artificial r))=3/5 ∧
      sInf (fixedBounds twoGaps (univ:Set (Params 0)))=3/5 := by
  obtain ⟨l,r,hlr,hL,hR,hall⟩:=artificial_actual_branches
  refine ⟨l,r,hlr,hall,artificial_full_curves hL hR,?_,?_,?_,artificial_two_gap_minimax hL hR⟩
  · intro δ hδ
    have h:=artificial_full_curves hL hR δ ⟨hδ.1,by linarith[hδ.2]⟩
    rw [h.1,h.2]
    exact artificial_curve_crossing.1 δ hδ
  · intro δ hδ
    have h:=artificial_full_curves hL hR δ ⟨by linarith[hδ.1],hδ.2⟩
    rw [h.1,h.2]
    exact artificial_curve_crossing.2.2.2 δ hδ
  · intro c
    rcases hall c with rfl|rfl
    · exact artificial_crossing_nonattained (Or.inl hL)
    · exact artificial_crossing_nonattained (Or.inr hR)
#print axioms artificial_curve_crossing
#print axioms artificial_two_gap_minimax
#print axioms artificial_section74
end SignCompetition.Zero
