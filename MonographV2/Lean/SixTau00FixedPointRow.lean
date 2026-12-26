import SixTau00OutputSound
import SixTau00Inverse
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 2000
set_option maxHeartbeats 300000
attribute [local irreducible] sixTauEnds sixTau00Braw sixTau00Bden

/-- Generic finite sum identity, proved without reducing graph inputs or
their many literal calibration coefficients. -/
theorem six_list_range_sum_fin {m:ℕ} (f:ℕ→ℝ):
    ((List.range m).map f).sum=∑ j:Fin m,f j:=by
  rw [←List.sum_toFinset f (List.nodup_range : (List.range m).Nodup),
    List.toFinset_range,←Fin.sum_univ_eq_sum_range]

/-- Exact row identity for arbitrary valuation of the original graph.
No graph or fixed-point reduction occurs in this identity. -/
theorem sixTau00_row_matrix_generic (target:ℕ→ℝ) (i:Fin 12):
    (List.range 12 |>.map (sixTau00RowTerm target i.val)).sum =
      (sixTau00Breal.mulVec (fun j : Fin 12 => target (sixTauEnds.getD j.val 0))) i := by
  rw [six_list_range_sum_fin]
  change (∑ j:Fin 12,sixTau00RowTerm target i.val j.val) =
    ∑ j:Fin 12,sixTau00Breal i j*target (sixTauEnds.getD j.val 0)
  apply Finset.sum_congr rfl
  intro j _
  simp only [sixTau00RowTerm,sixTau00Breal,sixTau00Bint,Matrix.smul_apply,
    Matrix.map_apply,smul_eq_mul,div_eq_inv_mul]

#print axioms sixTau00_row_matrix_generic
end
end ChapterSixVolume
