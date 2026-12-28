import SevenDistinctRead
import ArmContact

/-! The actual 39 equations at all seven parameter points, including
the inverse mark at the double position. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45 Set
open Radial (arm degreeAt)
noncomputable section
set_option maxRecDepth 7600
set_option maxHeartbeats 1200000

theorem packed_contact {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) {i : ℕ}
    (hi : i < 48) (hd : degreeAt i ≤ 24) :
    Radial.hi (chart y 0 0) i = sextic y i ∧ Radial.lo (chart y 0 0) i = quintic y i := by
  have a : root (chart y 0 0) 0 := (markChart_positions ..).mpr (Or.inl rfl)
  have e := Radial.arm_row a i
  rw [mark_left,zero_mul,add_zero] at e
  have e₀ := (mark_value hy hp (v:=0) (Or.inl rfl) hi hd).symm.trans e
  rw [fittedRow,zero_mul,add_zero] at e₀
  have e₁ := (arm_contact y i).unique (mark_jet hy hp hi hd)
  change Radial.hi (chart y 0 0) i + -1 * Radial.lo (chart y 0 0) i = _ at e₁
  exact ⟨by linarith only [e₀,e₁],e₀.symm⟩

theorem physical_39 {y v V : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hv : listed y v) (hV : listed y V) (h : v ≠ V ∨ (v = 0 ∧ V = 0)) :
    model 0 (chart y v V) = nil (cubicTarget y) := by
  have rows (i : ℕ) (hi : i < 48) :
      Radial.hi (chart y v V) i = sextic y i ∧ Radial.lo (chart y v V) i = quintic y i := by
    rcases le_or_gt (degreeAt i) 24 with hd | hd
    · rcases h with hne | ⟨rfl,rfl⟩
      · exact packed_nonzero hy hp hv hV hne hi hd
      exact packed_contact hy hp hi hd
    exact packed_absent _ y hi hd
  exact readback_39 y _ rfl (fun i hi => (rows i hi).1) (fun i hi => (rows i hi).2)

#print axioms packed_contact
#print axioms physical_39
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
