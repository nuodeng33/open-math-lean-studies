module

public import StructureCompetition.IsolatedGaps.Distant

/-! Signed variable slopes preserve the complete old readout. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def Signed (a : ℝ) := a = 1 ∨ a = -1

def Magnitude (a : ℝ) := a = 1 ∨ a = 2 ∨ a = 3

def nominal (u v w α μ : ℝ) (s : ℝ) := u - α*s*v - μ*s^2*w
def defect (u v w α μ wgt : ℝ) (s : ℝ) := nominal u v w α μ s - wgt*s^53

def FamilyEquation (Y : ℝ[X]) (α μ wgt s : ℝ) :=
  defect (Y.coeff 3) (Y.coeff 4) (Y.coeff 5) α μ wgt s = 0

def Moves (β : ℝ) (Y : ℝ[X]) :=
  ∃ α μ ν r s, Signed α ∧ Signed μ ∧ Signed ν ∧ Magnitude r ∧ 0 < s ∧
    |β| < s^3 ∧ FamilyEquation Y α μ (ν*r) s

variable {Y Z : ℝ[X]} {t α μ wgt s : ℝ}

theorem slope_inv (hm : Y-Z ∈ slopeOld t) :
    Y.coeff 3-t*Y.coeff 4 = Z.coeff 3-t*Z.coeff 4 ∧ Y.coeff 5 = Z.coeff 5 := by
  have h := ((slope_rule t).invariant).mpr hm
  have h₁ := clean_low_rows t Y
  have h₂ := clean_low_rows t Z
  rw [h] at h₁
  exact ⟨h₁.1.symm.trans h₂.1,h₁.2.symm.trans h₂.2⟩

theorem FamilyEquation.readout (h : FamilyEquation Y α μ wgt s)
    (hy : Y.coeff 56 = 1) (hz : Z.coeff 56 = 1) (hm : Z ∈ augment (slopeOld (α*s)) Y) :
    FamilyEquation Z α μ wgt s := by
  have hu := top_difference (slope_bound28 _) (by decide : 28 < 56) hm hz hy
  obtain ⟨h₃,h₅⟩ := slope_inv hu
  unfold FamilyEquation defect nominal
  rw [h₃,h₅]
  exact h

lemma Signed.abs {a : ℝ} (ha : Signed a) : |a| = 1 := by
  rcases ha with rfl|rfl <;> norm_num

lemma Signed.square {a : ℝ} (ha : Signed a) : a^2 = 1 := by
  rcases ha with rfl|rfl <;> norm_num

lemma Signed.ne_zero {a : ℝ} (ha : Signed a) : a ≠ 0 :=
  abs_pos.mp (by rw [ha.abs];norm_num)

lemma Magnitude.pos {a : ℝ} (ha : Magnitude a) : 0 < a := by
  rcases ha with rfl|rfl|rfl <;> norm_num

lemma Magnitude.lower {a : ℝ} (ha : Magnitude a) : 1 ≤ a := by
  rcases ha with rfl|rfl|rfl <;> norm_num

lemma Magnitude.upper {a : ℝ} (ha : Magnitude a) : a ≤ 3 := by
  rcases ha with rfl|rfl|rfl <;> norm_num

end

end StructureCompetition.IsolatedGaps
