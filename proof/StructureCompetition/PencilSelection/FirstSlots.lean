module

public import StructureCompetition.PencilSelection.OpenFromError

/-!
# A coordinate slice of dimension twenty-three

PENCIL-SELECTION.md §4. Vary the seven prefix entries and the sixteen
entries in slots 15 through 30. This keeps the two operands of A fixed
in their moving basis and keeps the quartic coefficient at -1/2.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def firstIndex (j : ℕ) := if j < 7 then j else j+8

def firstSlot (i : Fin 23) : Fin 43 := ⟨firstIndex i.val,by unfold firstIndex;split <;> omega⟩

def firstEmbed (v : FirstVector) : SeedVector :=
  ∑ i : Fin 23, Pi.single (firstSlot i) (v i)

def firstSlice (p : SeedVector) (v : FirstVector) := p + firstEmbed v

def firstChart (p : SeedVector) (v : FirstVector) := firstMap (firstSlice p v)

theorem firstSlot_injective : Function.Injective firstSlot := by
  intro i j he
  have ht := congrArg Fin.val he
  simp only [firstSlot,firstIndex] at ht
  split at ht <;> split at ht <;> omega

theorem firstEmbed_on (v : FirstVector) (i : Fin 23) :
    firstEmbed v (firstSlot i) = v i := by
  rw [firstEmbed,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hj
  exact Pi.single_eq_of_ne (firstSlot_injective.ne hj.symm) _

theorem firstEmbed_off (v : FirstVector) {k : Fin 43} (hk : k ∉ Set.range firstSlot) :
    firstEmbed v k = 0 := by
  rw [firstEmbed,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun he => hk ⟨i,he.symm⟩) _

theorem firstEmbed_bound (v : FirstVector) : ‖firstEmbed v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro j
  by_cases hj : j ∈ Set.range firstSlot
  · obtain ⟨i,rfl⟩ := hj
    rw [firstEmbed_on]
    exact norm_le_pi_norm v i
  rw [firstEmbed_off _ hj,norm_zero]
  exact norm_nonneg _

theorem firstSlice_sub (p : SeedVector) (v w : FirstVector) :
    firstSlice p v - firstSlice p w = firstEmbed (v-w) := by
  rw [firstSlice,firstSlice,add_sub_add_left_eq_sub]
  ext j
  by_cases hj : j ∈ Set.range firstSlot
  · obtain ⟨i,rfl⟩ := hj
    simp only [Pi.sub_apply,firstEmbed_on]
  simp only [Pi.sub_apply,firstEmbed_off _ hj,sub_self]

theorem firstSlice_mem (p : SeedVector) {v : FirstVector} (hv : v ∈ Metric.closedBall 0 jetRadius) :
    firstSlice p v ∈ jetBox p := by
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm,firstSlice,add_sub_cancel_left]
  exact (firstEmbed_bound v).trans (by simpa [Metric.mem_closedBall] using hv)

theorem dominant_of_error {p : SeedVector} {B : FirstVector →ₗ[ℝ] FirstVector}
    (h : FirstError B (firstChart p)) : firstDominant := by
  refine ⟨firstSlice p 0,mem_of_superset h.open_range ?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨_,rfl⟩

end
end StructureCompetition.PencilSelection
