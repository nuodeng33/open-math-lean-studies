import Chapter10Unique101
import Chapter10Upper101

/-! The finite check at the historical residue 52.
The Jacobian columns are in (Y,z) order and the error parameters in
(η,λ,ℓ) order. The twelve-row determinant uses the full coefficient list. -/
namespace StructureCompetition.Physical45.CompensationRoots.Check101
set_option autoImplicit false
set_option maxRecDepth 9000

def lowJac (v : K) : Matrix (Fin 2) (Fin 2) K :=
  !![(atRow v 1 0).1.d, (atRow v 0 1).1.d;
     (atRow v 1 0).2.d, (atRow v 0 1).2.d]

def errorJac : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i =>
    let a := row (![27,66,25] i)
    ![a.1,a.2.1,a.2.2]

theorem low_jac (v : K) : (lowJac v).det = detLower v := by
  rw [Matrix.det_fin_two]
  change _ - (atRow v 0 1).1.d * (atRow v 1 0).2.d = _
  rw [mul_comm (atRow v 0 1).1.d]
  rfl

theorem error_jac : errorJac.det = 93 := by
  rw [Matrix.det_fin_three]
  decide +kernel

/-- All the old numerical assertions in one endpoint. -/
theorem printed_arithmetic :
    lift % 101 = 52 ∧ poly lift % 101^3 = 0 ∧ slope 52 % 101 = 6 ∧
    pos 15 = 0 ∧ pos 75 = 0 ∧ pos 97 = 0 ∧
    Valid 0 ∧ Valid 27 ∧ Valid 66 ∧ Valid 25 ∧
    (lowJac 27).det = 90 ∧ (lowJac 66).det = 90 ∧ (lowJac 25).det = 26 ∧
    M12.det = 38 ∧ errorJac.det = 93 ∧
    (solalphaRow.modValue 0,sollambdaRow.modValue 0,solellRow.modValue 0) =
      ((10,10,52) : K × K × K) ∧
    error 10 10 52 27 = 0 ∧ error 10 10 52 66 = 0 ∧ error 10 10 52 25 = 0 ∧
    readout 10 10 52 ⟨0,1⟩ = ⟨24,52⟩ ∧ (1+(77/9)*10:K) = 8 := by
  obtain ⟨a,b,c⟩ := simple_lift
  obtain ⟨d,e,f,_⟩ := positions
  obtain ⟨l,m,n,o⟩ := legal
  obtain ⟨x,y,z⟩ := lower_three
  rw [low_jac,low_jac,low_jac]
  exact ⟨a,b,c,d,e,f,l,m,n,o,x,y,z,upper_det,error_jac,solution_from_lift.1,solves⟩

#print axioms printed_arithmetic
end StructureCompetition.Physical45.CompensationRoots.Check101
