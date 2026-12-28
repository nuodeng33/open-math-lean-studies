module

public import StructureCompetition.PencilSelection.FirstSlots

/-!
# Derivative bounds on the selected coordinates alone

PENCIL-SELECTION.md §4. Retain the exact 43-coordinate expression
for each coefficient of F. Only entries on the selected slice have
to approximate a coordinate functional.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure FirstChecked (u : DyadicJet) (i : Fin 23) : Prop where
  curve : u.curve ≤ 2^90
  row : ∀ j : Fin 23, |u.entry (firstSlot j)-identityEntry (firstSlot i) (firstSlot j)| ≤ 1/512

def firstTestRow (u : DyadicJet) (i : ℕ) : Bool :=
  decide (u.curve ≤ 2^90) &&
    checkCount (fun j => slopeCheck u (firstIndex i) (firstIndex j)) 23

variable {u : DyadicJet} {i : Fin 23} {p : SeedVector} {f : SeedVector → ℝ}

theorem firstTestRow_spec (h : firstTestRow u i.val = true) : FirstChecked u i := by
  simp only [firstTestRow,Bool.and_eq_true,decide_eq_true_eq,checkCount_spec] at h
  exact ⟨h.1,fun j => entry_checked (h.2 _ j.isLt)⟩

theorem FirstChecked.difference (h : FirstChecked u i) (x : FirstVector) :
    |u.evaluate (firstEmbed x)-x i| ≤ 43*((1/512)*‖x‖) := by
  have he : ∑ j, identityEntry (firstSlot i) j*firstEmbed x j = x i := by
    simp [identityEntry,firstEmbed_on]
  rw [DyadicJet.evaluate,← he,← Finset.sum_sub_distrib]
  apply jet_sum_bound
  intro j
  rw [← sub_mul]
  by_cases hj : j ∈ Set.range firstSlot
  · obtain ⟨k,rfl⟩ := hj
    rw [firstEmbed_on]
    exact abs_product_bound (h.row k) (by rw [← Real.norm_eq_abs];exact norm_le_pi_norm x k)
  rw [firstEmbed_off _ hj,mul_zero,abs_zero]
  positivity

theorem FirstChecked.error (h : FirstChecked u i) (hf : JetModels p u f) {x y : FirstVector}
    (hx : x ∈ Metric.closedBall 0 jetRadius) (hy : y ∈ Metric.closedBall 0 jetRadius) :
    |f (firstSlice p x)-f (firstSlice p y)-(x-y) i| ≤ (1/4)*‖x-y‖ := by
  have hs := hf.curve _ (firstSlice_mem p hx) _ (firstSlice_mem p hy)
  rw [firstSlice_sub] at hs
  have he := (abs_add_le _ _).trans (add_le_add hs (h.difference (x-y)))
  rw [sub_add_sub_cancel] at he
  have hu : (u.curve:ℝ) ≤ 2^90 := by exact_mod_cast h.curve
  have ht := mul_le_mul (mul_le_mul_of_nonneg_right hu jetRadius_pos.le)
    (firstEmbed_bound (x-y)) (norm_nonneg _) (mul_nonneg (by norm_num) jetRadius_pos.le)
  unfold jetRadius at ht he
  linarith only [ht,he,norm_nonneg (x-y)]

end
end StructureCompetition.PencilSelection
