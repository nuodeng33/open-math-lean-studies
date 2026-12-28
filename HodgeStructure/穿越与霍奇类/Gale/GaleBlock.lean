import GaleMeasure

open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace GaleCharge


/-- Entries of one parallel class, including their signed integer lengths. -/
structure Block where
  size : ℕ
  shift : Fin size → C
  speed : Fin size → ℤ
  active : ∀ i, speed i ≠ 0

namespace Block

def drift (B : Block) := ∑ i, B.speed i
def offset (B : Block) : C := ∑ i, B.shift i
def wave (B : Block) (z : C) : ℝ := ∑ i, center (row (B.shift i) (B.speed i) z)
def power (B : Block) : ℝ := ∫ z, B.wave z ^ 2

abbrev proj : ℝ →+ C := QuotientAddGroup.mk' _

theorem residue (B : Block) (z : C) :
    (B.wave z : C) = row B.offset B.drift z := by
  change proj (B.wave z) = _
  unfold wave
  rw [map_sum]
  have he (x : C) : proj (center x) = x := coe_center x
  simp only [he, row, Finset.sum_add_distrib, drift, offset, Finset.sum_smul]

theorem meas (B : Block) : Measurable B.wave := by
  unfold wave
  exact Finset.measurable_fun_sum _ fun i _ =>
    center_meas.comp (row_preserves _ (B.active i)).measurable

theorem bdd (B : Block) (z : C) : ‖B.wave z‖ ≤ (B.size : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin B.size, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
      (norm_center _).trans (by norm_num)
    _ = _ := by simp

theorem int (B : Block) : Integrable B.wave :=
  (integrable_const (B.size : ℝ)).mono' B.meas.aestronglyMeasurable (.of_forall B.bdd)

theorem quad (B : Block) : Integrable (fun z => (B.wave z)^2) := by
  simp_rw [sq]
  exact B.int.bdd_mul B.int.aestronglyMeasurable (.of_forall B.bdd)

theorem mean (B : Block) : ∫ z, B.wave z = 0 := by
  unfold wave
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    exact fun i _ => (change (row_preserves _ (B.active i)) center_meas).trans center_integral
  · exact fun i _ =>
      ((row_preserves _ (B.active i)).integrable_comp center_int.aestronglyMeasurable).2 center_int

def floorCost (B : Block) : ℝ := if B.drift = 0 then 0 else 1/12

def simple (B : Block) : Prop :=
  ∀ᵐ z, B.wave z = if B.drift = 0 then 0 else center (row B.offset B.drift z)

theorem lower (B : Block) : B.floorCost ≤ B.power ∧
    (B.power = B.floorCost → B.simple) := by
  by_cases e : B.drift = 0
  · have ha : 0 ≤ᵐ[volume] fun z => B.wave z ^ 2 := .of_forall fun _ => sq_nonneg _
    simp only [floorCost, power, simple, ite_eq_left e]
    refine ⟨integral_nonneg_of_ae ha, fun ht => ?_⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae ha B.quad).mp ht] with z hz
    simpa using hz
  · simp only [floorCost, power, simple, ite_eq_right e]
    exact gap_line B.quad B.offset e B.residue

end Block

end GaleCharge
