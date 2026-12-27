module

public import StructureCompetition.Physical45.PackedArms

/-! The arm rows include the two actual free residuals. The output rows use all 39 active slots. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

open Polynomial Marks45
open scoped Polynomial

def side (w : Eleven) (d : Thirteen) (i : ℕ) :=
  d 7 * rowT w i + d 8 * rowH w i + d 9 * (if i = 1 then 1 else 0) +
    (if i = 0 then d 10 else 0) + d 11 * (if i = 12 then 1 else 0) +
    d 12 * (if i = 24 then 1 else 0)

def arm (w : Eleven) (d : Thirteen) (v : ℝ) (n : ℕ) :=
  d 0 * mulN w d (rowN w d) n + mulN w d (rowM w d) n +
    v * mulM w d (rowM w d) n + side w d n

def target (w : Eleven) (f g : ℕ → ℝ) (n : ℕ) :=
  convolution f g n + (w 9 * rowT w n + w 10 * rowH w n)

lemma arm_eq (z : Marks45.Chart) (v : ℝ) (n : ℕ) :
    (V X (X^12) z v).coeff n = arm z.1 (interpolate z v) v n := by
  have en (s : Eleven) (d : Thirteen) : (N X (X^12) s d).coeff = rowN s d :=
    funext (rowN_eq s d)
  have em (s : Eleven) (d : Thirteen) : (M X (X^12) s d).coeff = rowM s d :=
    funext (rowM_eq s d)
  simp only [V,value,arm,readout,side,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,
    show (X^12 : ℝ[X])^2 = X^24 from (pow_mul ..).symm,
    rowH_eq,rowT_eq,pow_two,mulN_eq,mulM_eq,en,em]

lemma arm_row {z : Marks45.Chart} {v : ℝ} (hv : root z v) (n : ℕ) :
    arm z.1 (interpolate z v) v n = lo z n + v * (hi z n + z.1 8 * lo z n) := by
  rw [← arm_eq,at_position _ _ hv,coeff_add,coeff_C_mul,coeff_add,coeff_C_mul]
  rfl

lemma target_eq (z : Marks45.Chart) (n : ℕ) :
    (output X (X^12) z).coeff n = target z.1 (hi z) (lo z) n := by
  rw [output,freePart,coeff_add,prod_layer,coeff_add,coeff_C_mul,coeff_C_mul,
    rowT_eq,rowH_eq,target]

lemma at_slot {z : Marks45.Chart} {w : Cubic} (h : model 0 z = nil w)
    (i j : ℕ) (hj : j < 4) (hij : 3 ≤ 4*i+j ∧ 4*i+j ≤ 42 ∧ 4*i+j ≠ 4) :
    target z.1 (hi z) (lo z) (i+12*j) =
      if hj' : j = 3 ∧ i < 10 then w ⟨i,hj'.2⟩ else 0 := by
  obtain ⟨a,ha⟩ := (slot_iff (4*i+j)).mpr hij
  have he := congrFun h a
  have hc : (4*i+j)%4 = j := by omega
  have hd : (4*i+j)/4 = i := by omega
  rw [packed_model,target_eq] at he
  simpa only [nil,ha,address,hc,hd] using he

end
end StructureCompetition.Physical45.Radial
