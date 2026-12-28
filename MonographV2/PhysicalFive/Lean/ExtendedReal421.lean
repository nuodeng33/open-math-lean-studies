import ExtraColumn421
import RayMatricesAssemble
import Blocks421

/-! Retaining the second symmetric coordinate at the contact gives the
five by five test on the same inverse as the four independent walls. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open MF25.Crossing44.Reconstructed MF25.RayJet Transition45 BoxCheck.Four
open scoped Matrix

def extendedReal (J : Site → Active →L[ℝ] Marks45.Chart) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    let v : Active := Pi.single (extendedSlots421 j) 1
    ![piCLM (J contactSite v), sigmaCLM (J (mixed 0) v), sigmaCLM (J (mixed 1) v),
      sigmaCLM (J (mixed 2) v), sigmaCLM (J contactSite v)] i

variable {z : Roots} {k : K} {u : Fin 3 → K} {V : RealMatrices39}

theorem extended_reduction (hV : ∀ i r s, FRed (V i r s) (tableInverse k u i r s))
    (i j : Fin 5) :
    FRed (extendedReal (inverseFamily V) i j)
      ((extendedRows421.submatrix (extendOrder421 (posIndex ∘ u)) id) i j) := by
  obtain ⟨top,rows,bot⟩ := extended_entries421 (scaleIndex k)
  fin_cases i
  · change FRed _ (extendedRows421 0 j)
    rw [← top]
    exact (red_inverse_column (hV contactSite) (extendedSlots421 j)).pi
  · change FRed _ (extendedRows421 (posIndex (u 0)).succ.castSucc j)
    rw [← rows]
    exact (red_inverse_column (hV (mixed 0)) (extendedSlots421 j)).sigma
  · change FRed _ (extendedRows421 (posIndex (u 1)).succ.castSucc j)
    rw [← rows]
    exact (red_inverse_column (hV (mixed 1)) (extendedSlots421 j)).sigma
  · change FRed _ (extendedRows421 (posIndex (u 2)).succ.castSucc j)
    rw [← rows]
    exact (red_inverse_column (hV (mixed 2)) (extendedSlots421 j)).sigma
  · change FRed _ (extendedRows421 4 j)
    rw [← bot]
    exact (red_inverse_column (hV contactSite) (extendedSlots421 j)).sigma

theorem Reduced.extended_rank (h : Reduced z k u)
    (hV : ∀ i r s, FRed (V i r s) (tableInverse k u i r s)) :
    (extendedReal (inverseFamily V)).det ≠ 0 :=
  FRed.det (extended_reduction hV) (extended_permute421 _ h.permutes)

theorem both_minors_from_rows (rows : ∀ i j, LocalRow i j) (r : AtRoot z) :
    ∃ V : RealMatrices39, (∀ i, V i * chartMatrix (flatModel z i) = 1) ∧
      CrossingMatrices z (inverseFamily V) ∧
      (jetRowMatrix (inverseFamily V)).det ≠ 0 ∧ (extendedReal (inverseFamily V)).det ≠ 0 := by
  obtain ⟨k,u,hr⟩ := reduce_all z r
  obtain ⟨V,hV,hleft,hm⟩ := hr.actual_matrices blocks_inverse (hr.matches rows)
  exact ⟨V,hleft,hm,FRed.det (red_minor hV) hr.table_rank,hr.extended_rank hV⟩

#print axioms extended_reduction
#print axioms Reduced.extended_rank
#print axioms both_minors_from_rows
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
