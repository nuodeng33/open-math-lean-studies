import SixTau00FixedPointRow
import SixTau00FixedPointInput
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 2000
set_option maxHeartbeats 200000

attribute [local irreducible] sixTauOps sixTauEnds sixTau00Rows sixTau00Centers sixTau00Braw sixTau00InputModel sixTau00InputReal sixTau00Radius sixTau00Bden

def sixTau00RootVec (p:Fin 26→ℝ) (w:Fin 12→ℝ) (j:Fin 12):ℝ:=
  evalGraphReal sixTauOps (sixTau00InputReal (sixTauJoin p w)) (sixTauEnds.getD j.val 0)

theorem sixTau00RootVec_continuous (p:Fin 26→ℝ) (j:Fin 12):
    Continuous (fun w=>sixTau00RootVec p w j):=by
  unfold sixTau00RootVec
  exact evalGraphReal_continuous sixTauOps (fun w=>sixTau00InputReal (sixTauJoin p w))
    (sixTau00Input_continuous p) (sixTauEnds.getD j.val 0)

theorem sixTau00_row_matrix (p:Fin 26→ℝ) (w:Fin 12→ℝ) (i:Fin 12):
    (List.range 12 |>.map (sixTau00RowTerm (evalGraphReal sixTauOps
      (sixTau00InputReal (sixTauJoin p w))) i.val)).sum=
      (sixTau00Breal.mulVec (sixTau00RootVec p w)) i := by
  unfold sixTau00RootVec
  exact sixTau00_row_matrix_generic
    (evalGraphReal sixTauOps (sixTau00InputReal (sixTauJoin p w))) i


#print axioms sixTau00RootVec_continuous
#print axioms sixTau00_row_matrix
end
end ChapterSixVolume
