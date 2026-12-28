module

public import StructureCompetition.Physical45.PackedPure
public import StructureCompetition.Physical45.PackedFirst
public import StructureCompetition.Physical45.PackedSecond
public import StructureCompetition.Physical45.PackedThird

/-! Distinct positions force both coefficients of each affine row. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45 Marks45
noncomputable section

lemma read_affine {z : Marks45.Chart} (hd : 0 < discriminant z) (n : ℕ) (c r : ℝ)
    (e : ∀ v : ℝ, arm z.1 (interpolate z v) v n = c + v*r) :
    lo z n = c ∧ hi z n = r - z.1 8*c := by
  have l := (e (minus z)).symm.trans (arm_row ((position_roots hd.le).mpr (Or.inr rfl)) n)
  have u := (e (plus z)).symm.trans (arm_row ((position_roots hd.le).mpr (Or.inl rfl)) n)
  have h : hi z n + z.1 8 * lo z n = r := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (position_order hd).ne')
    linear_combination l - u
  rw [h] at l
  have z0 := add_right_cancel l
  rw [← z0] at h ⊢
  exact ⟨rfl,eq_sub_of_add_eq h⟩

variable {z : Marks45.Chart}

lemma head_5 (hd : 0 < discriminant z) :
    lo z 5 = 1 ∧ hi z 5 = (0) - z.1 8*(1) := by
  apply read_affine hd
  intro v
  rw [arm_5]
  ring

lemma head_6 (hd : 0 < discriminant z) :
    lo z 6 = 0 ∧ hi z 6 = (1) - z.1 8*(0) := by
  apply read_affine hd
  intro v
  rw [arm_6]
  ring

lemma head_16 (hd : 0 < discriminant z) :
    lo z 16 = z.1 0 + z.1 1 ∧ hi z 16 = (2*z.1 2) - z.1 8*(z.1 0 + z.1 1) := by
  apply read_affine hd
  intro v
  rw [arm_16]
  ring

lemma head_17 (hd : 0 < discriminant z) :
    lo z 17 = 0 ∧ hi z 17 = (2*z.1 1) - z.1 8*(0) := by
  apply read_affine hd
  intro v
  rw [arm_17]
  ring

lemma head_28 (hd : 0 < discriminant z) :
    lo z 28 = z.1 3 + z.1 4 ∧ hi z 28 = (z.1 1^2 + 2*z.1 5) - z.1 8*(z.1 3 + z.1 4) := by
  apply read_affine hd
  intro v
  rw [arm_28]
  ring

lemma head_29 (hd : 0 < discriminant z) :
    lo z 29 = 0 ∧ hi z 29 = (2*z.1 4) - z.1 8*(0) := by
  apply read_affine hd
  intro v
  rw [arm_29]
  ring

lemma head_39 (hd : 0 < discriminant z) :
    lo z 39 = -2*z.1 0*z.1 3 + 2*z.1 0*z.1 4 + 2*z.1 1*z.1 3 + 2*z.1 6 ∧ hi z 39 = (2*z.1 1*z.1 5 + 2*z.1 2*z.1 4 + 2*z.1 7) - z.1 8*(-2*z.1 0*z.1 3 + 2*z.1 0*z.1 4 + 2*z.1 1*z.1 3 + 2*z.1 6) := by
  apply read_affine hd
  intro v
  rw [arm_39]
  ring

lemma head_40 (hd : 0 < discriminant z) :
    lo z 40 = 0 ∧ hi z 40 = (-4*z.1 0*z.1 3 + 2*z.1 0*z.1 4 + 2*z.1 1*z.1 3 + 2*z.1 1*z.1 4 + 2*z.1 6) - z.1 8*(0) := by
  apply read_affine hd
  intro v
  rw [arm_40]
  ring

lemma head_41 (hd : 0 < discriminant z) :
    lo z 41 = 0 ∧ hi z 41 = (0) - z.1 8*(0) := by
  apply read_affine hd
  intro v
  rw [arm_41]
  ring

end
end StructureCompetition.Physical45.Radial
