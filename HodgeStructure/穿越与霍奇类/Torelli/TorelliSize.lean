import TorelliImage
noncomputable section
namespace Torelli
open LinearMap Module

variable {E H D C : Type*}
  [AddCommGroup E] [Module ℚ E] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup D] [Module ℚ D] [AddCommGroup C] [Module ℚ C]

variable (s : Frame E H D C)

theorem inj_sensed (h : Detects s) :
    Function.Injective (s.tau.comp (LinearMap.range (sensed s)).subtype) := by
  rintro ⟨_,z,rfl⟩ ⟨_,w,rfl⟩ hi
  apply Subtype.ext
  change sensed s z = sensed s w
  apply sub_eq_zero.mp
  apply h
  · rw [map_sub,projects,projects,sub_self]
  · rw [map_sub,sub_eq_zero]
    exact hi

theorem image_size (h : Detects s) :
    finrank ℚ (LinearMap.range (relativeShift s)) =
    finrank ℚ (LinearMap.range (sensed s)) := by
  have hr := LinearMap.finrank_range_of_inj (inj_sensed s h)
  rw [LinearMap.range_comp,Submodule.range_subtype] at hr
  rw [visible_images]
  exact hr

theorem one_witness (h : Detects s) :
    (∃ x : E, s.abs x = 0 ∧ s.g x ≠ x) ↔
    (∃ z : LinearMap.ker s.j, sensed s z ≠ 0) := by
  have h0 : ∀ z : LinearMap.ker s.j, s.tau (sensed s z) = 0 ↔ sensed s z = 0 :=
    fun z => ⟨h _ (projects s z),fun hz => by rw [hz,map_zero]⟩
  rw [← not_iff_not]
  push Not
  rw [fixes_iff]
  exact forall_congr' h0

variable [Module.Finite ℚ D]

theorem all_costs (h : Detects s) :
    finrank ℚ (LinearMap.range (relativeShift s)) +
    finrank ℚ (LinearMap.ker (sensed s)) + finrank ℚ (LinearMap.range s.j) =
    finrank ℚ D := by
  rw [image_size s h,(sensed s).finrank_range_add_finrank_ker,
    add_comm,s.j.finrank_range_add_finrank_ker]

theorem max_iff (h : Detects s) :
    finrank ℚ (LinearMap.range (relativeShift s)) + finrank ℚ (LinearMap.range s.j) =
    finrank ℚ D ↔ Function.Injective (sensed s) := by
  have t := all_costs s h
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  omega

end Torelli
