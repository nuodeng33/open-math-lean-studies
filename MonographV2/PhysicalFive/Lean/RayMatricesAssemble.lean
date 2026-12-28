import RayMatricesMatches
import RayMatricesFinal

/-! The row permutations only reflect the order of the three finite roots.
The corrected real matrices and their first inverse columns are retained. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
open MF25.Crossing44.Reconstructed MF25.RayJet Transition45 BoxCheck.Four
open scoped Matrix

theorem row_det421 : rowTable421.det = 145 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three]
  decide +kernel

theorem rank_by_rows421 {T : Matrix (Fin 4) (Fin 4) K}
    (rows : ∀ i, ∃ j, ∀ l, T j l = rowTable421 i l) :
    T.det ≠ 0 := by
  have hr : rowTable421.det ≠ 0 := by rw [row_det421]; decide
  have inj : Function.Injective rowTable421.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      (rowTable421.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hr))
  apply isUnit_iff_ne_zero.mp
  apply T.isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  apply inj
  funext i
  obtain ⟨j,hj⟩ := rows i
  have he := congrFun h j
  change dotProduct (T j) x = dotProduct (T j) y at he
  rw [show T j = rowTable421 i from funext hj] at he
  exact he

theorem small_slot_eq (j) : smallSlot421 j = cubicSlot j := by fin_cases j <;> rfl

variable {z : Roots} {k : K} {u : Fin 3 → K}

theorem Reduced.table_rank (h : Reduced z k u) : (minor421 (tableInverse k u)).det ≠ 0 := by
  have surj := Finite.surjective_of_injective h.permutes
  apply rank_by_rows421
  intro i
  refine Fin.cases ?_ (fun m => ?_) i
  · refine ⟨0,fun j => ?_⟩
    have e := (normal_values421 (scaleIndex k)).1 j
    rw [small_slot_eq] at e
    exact e
  obtain ⟨l,hl⟩ := surj m
  refine ⟨l.succ,fun j => ?_⟩
  have e := (normal_values421 (scaleIndex k)).2 m j
  rw [small_slot_eq,←hl] at e
  rw [←hl]
  exact e

theorem Reduced.certificate (h : Reduced z k u)
    (right : ∀ i j, B i j * C i j = 1) (a : Matches421 k u) :
    Certificate421 (model421 k u) (tableInverse k u) (observer421 k u)
      (cubeModel421 k u (tableInverse k u)) (cubeShape421 k u (tableInverse k u)) := by
  refine ⟨fun i => ?_,h.table_rank,?_,fun j => ?_⟩
  · rw [←a.model]
    exact right _ _
  · intro i j he
    apply h.injective_slots
    apply speed_injective421
    rw [← speed_values421 (scaleIndex k) (slotMap u i),← speed_values421 (scaleIndex k) (slotMap u j),
      a.shape,a.shape]
    exact he
  rw [←a.cubic_model,←a.cubic_shape,←a.shape]
  exact odd_values421 (scaleIndex k) (posIndex (u j))

theorem Reduced.actual_matrices (h : Reduced z k u)
    (right : ∀ i j, B i j * C i j = 1) (a : Matches421 k u) :
    ∃ V : RealMatrices39,
      (∀ i r s, FRed (V i r s) (tableInverse k u i r s)) ∧
      (∀ i, V i * chartMatrix (flatModel z i) = 1) ∧
      CrossingMatrices z (inverseFamily V) := by
  let C₀ := tableInverse k u
  have hc := h.certificate right a
  have tr := h.transfer C₀
  have e (i) := real_inverse_exists (A:=chartMatrix (flatModel z i)) (B:=model421 k u i)
    (C:=C₀ i) (tr.model i) (hc.right i)
  choose V ha v using e
  refine ⟨V,v,ha,fun i => red_chart_inverse (ha i),rank_transfer v hc.rank,?_,?_⟩
  · intro i j eq
    by_contra ne
    have sep := (tr.velocity v i).separates (tr.velocity v j) (hc.separate.ne ne)
    exact sep (congrArg (fun A : Transition45.Shape →L[ℝ] Transition45.Shape =>
      A (Pi.single 0 1) 0) eq)
  intro j eq
  have nz := (tr.odd_piece v j).nonzero (sub_ne_zero.mpr (hc.cubic j))
  rw [eq] at nz
  exact nz rfl

#print axioms row_det421
#print axioms Reduced.table_rank
#print axioms Reduced.certificate
#print axioms Reduced.actual_matrices
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
