import Chapter10Lift101
import Chapter10Errors101

/-! Use the lifted rational values in the actual positions and the upper row.
The integer congruence remains valid for every representative of the lift. -/
namespace StructureCompetition.Physical45.CompensationRoots.Check101
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

theorem any_representative {q : Row} {j : ℕ} {s : ℤ} (h : Cancels q j s) (u : ℤ) :
    (101:ℤ)^(j+1) ∣ q.n (lift + 101^3*u) - q.d*s := by
  obtain ⟨le,_,d,n,_,c⟩ := h
  have hn : (101:ℤ)^j ∣ q.n lift := Int.dvd_iff_emod_eq_zero.mpr n
  have hd : (101:ℤ)^j ∣ q.d := Int.dvd_iff_emod_eq_zero.mpr d
  obtain ⟨a,ha⟩ := Int.dvd_iff_emod_eq_zero.mpr c
  have h₀ : (101:ℤ)^(j+1) ∣ q.n lift - q.d*s := by
    refine ⟨a,?_⟩
    calc
      _ = q.n lift / 101^j * 101^j - q.d / 101^j * 101^j * s := by
        rw [Int.ediv_mul_cancel hn,Int.ediv_mul_cancel hd]
      _ = 101^j * (q.n lift / 101^j - q.d / 101^j * s) := by ring
      _ = _ := by rw [ha,pow_succ]; ring
  have hdv := pow_dvd_pow (101:ℤ) (show j+1 ≤ 3 by omega)
  rw [lifted_eval,add_sub_right_comm]
  exact dvd_add h₀ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdv _) _)

def Row.modValue (q : Row) (j : ℕ) : K :=
  ((q.n lift / 101^j : ℤ) : K) / ((q.d / 101^j : ℤ) : K)

theorem positions_from_lift (u : K) :
    pos u = pos0Row.modValue 2 + pos1Row.modValue 2*u + pos2Row.modValue 2*u^2 +
        pos3Row.modValue 1*u^3 := by
  rw [show pos0Row.modValue 2 = 14 by decide +kernel,
    show pos1Row.modValue 2 = 65 by decide +kernel,
    show pos2Row.modValue 2 = 29 by decide +kernel,
    show pos3Row.modValue 1 = 76 by decide +kernel]
  rfl

theorem branch_from_lift (v : J) :
    argY v = (⟨(lift:K),0⟩ : J) - (⟨tangentSlopeRow.modValue 1,0⟩ : J)*v := by
  rw [show tangentSlopeRow.modValue 1 = 84 by decide +kernel,show (lift:K) = 52 by decide +kernel]
  rfl

theorem solution_from_lift :
    let a := solalphaRow.modValue 0
    let l := sollambdaRow.modValue 0
    let e := solellRow.modValue 0
    (a,l,e) = ((10,10,52) : K × K × K) ∧
    readout a l e ⟨0,1⟩ = ⟨solH0Row.modValue 0,solH1Row.modValue 1⟩ ∧
    error a l e 27 = 0 ∧ error a l e 66 = 0 ∧ error a l e 25 = 0 ∧ 1+(77/9)*l = 8 := by
  decide +kernel

#print axioms any_representative
#print axioms positions_from_lift
#print axioms branch_from_lift
#print axioms solution_from_lift
end StructureCompetition.Physical45.CompensationRoots.Check101
