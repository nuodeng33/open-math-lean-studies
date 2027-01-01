import FermatLaneTranslate

namespace FermatLane

theorem f2 : ∀ i : Fin 20, ∀ j : Fin 54, dist (height (mult i)) 2 (j.val+1) = 0 := by
  set_option maxHeartbeats 6000000 in decide +kernel

theorem f5 : ∀ i : Fin 20, ∀ j : Fin 21, dist (height (mult i)) 5 (j.val+1) = 0 := by
  set_option maxHeartbeats 6000000 in decide +kernel

theorem f11 : ∀ i : Fin 20, ∀ j : Fin 9, dist (height (mult i)) 11 (j.val+1) = 0 := by
  set_option maxHeartbeats 6000000 in decide +kernel

theorem height_ok (i : Fin 20) : Laws (height (mult i)) := by
  constructor
  · simp [height]
  · revert i
    decide +kernel
  · rintro (_|a) ha hb
    · omega
    exact reflect_units i ⟨a,by omega⟩
  · rintro p (_|a) hp h1 h2
    · omega
    rcases hp with rfl|rfl|rfl
    · exact f2 i ⟨a,by omega⟩
    · exact f5 i ⟨a,by omega⟩
    · exact f11 i ⟨a,by omega⟩

theorem row_zero (i : Fin 20) : enlarged ≤ LinearMap.ker (row i) := by
  apply sup_le
  · rw [base_eq]
    simp only [row_at]
    exact height_ok i
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, seed_eval]
    simp only [row_at]
    exact alpha_zero i

end FermatLane
