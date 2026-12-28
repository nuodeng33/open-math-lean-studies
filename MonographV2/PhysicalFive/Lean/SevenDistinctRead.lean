import SevenConvolution
import SevenArmReadout

/-! The actual 39 equations at all six pairs of distinct positions. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45 Set
open Radial (arm degreeAt)
noncomputable section
set_option maxRecDepth 7600
set_option maxHeartbeats 1200000

theorem solve_line (a b f g v V : ℝ) (hne : v ≠ V)
    (hv : a + v*(b-a) = g + v*(f-g)) (hV : a + V*(b-a) = g + V*(f-g)) :
    f = b ∧ g = a := by
  have h : (V-v)*((f-g)-(b-a)) = 0 := by linear_combination hv-hV
  have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne.symm))
  rw [e] at hv
  have eg := add_right_cancel hv
  exact ⟨by linarith only [e,eg],eg.symm⟩

theorem packed_nonzero {y v V : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hv : listed y v) (hV : listed y V) (hne : v ≠ V) {i : ℕ}
    (hi : i < 48) (hd : degreeAt i ≤ 24) :
    Radial.hi (chart y v V) i = sextic y i ∧ Radial.lo (chart y v V) i = quintic y i := by
  have a : root (chart y v V) v := (markChart_positions ..).mpr (Or.inl rfl)
  have b : root (chart y v V) V := (markChart_positions ..).mpr (Or.inr rfl)
  have h₁ := Radial.arm_row a i
  have h₂ := Radial.arm_row b i
  rw [mark_left] at h₁
  rw [mark_right] at h₂
  have e : (chart y v V).1 8 = -1 := rfl
  rw [e,neg_one_mul,← sub_eq_add_neg] at h₁ h₂
  exact solve_line _ _ _ _ _ _ hne
    ((mark_value hy hp hv hi hd).symm.trans h₁) ((mark_value hy hp hV hi hd).symm.trans h₂)

theorem packed_absent (z : Marks45.Chart) (y : ℝ) {i : ℕ}
    (hi : i < 48) (hd : 24 < degreeAt i) :
    Radial.hi z i = sextic y i ∧ Radial.lo z i = quintic y i := by
  have h₁ : Radial.hi z i = 0 := (Radial.hi_eq z i).trans (ite_eq_right (not_le.mpr hd))
  have h₂ : Radial.lo z i = 0 :=
    (Radial.lo_eq z i).trans (ite_eq_right (not_le.mpr (lt_trans (by decide) hd)))
  rw [h₁,h₂]
  unfold degreeAt at hd
  interval_cases i <;> first | omega | exact ⟨rfl,rfl⟩ | exact ⟨(add_zero _).symm,rfl⟩

theorem physical_distinct {y v V : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hv : listed y v) (hV : listed y V) (hne : v ≠ V) :
    model 0 (chart y v V) = nil (cubicTarget y) := by
  have rows (i : ℕ) (hi : i < 48) :
      Radial.hi (chart y v V) i = sextic y i ∧ Radial.lo (chart y v V) i = quintic y i := by
    rcases le_or_gt (degreeAt i) 24 with hd | hd
    · exact packed_nonzero hy hp hv hV hne hi hd
    exact packed_absent _ y hi hd
  exact readback_39 y _ rfl (fun i hi => (rows i hi).1) (fun i hi => (rows i hi).2)

#print axioms packed_nonzero
#print axioms physical_distinct
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
