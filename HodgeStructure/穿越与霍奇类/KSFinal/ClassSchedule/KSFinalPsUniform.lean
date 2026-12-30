import KSFinalPsLift

namespace KSFinal
namespace ClassSchedule

theorem finite_threshold {V : Type*} {read : ℕ → Set V} (s : Finset V)
    (h : ∀ v ∈ s, ∃ M : ℕ, ∀ m ≥ M, v ∈ read m) :
    ∃ M : ℕ, ∀ m ≥ M, (s : Set V) ⊆ read m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ => by simp⟩
  | @insert v s hv ih =>
    obtain ⟨t,ht⟩ := h v (by simp)
    obtain ⟨u,hu⟩ := ih (fun z hz => h z (by simp [hz]))
    refine ⟨t+u,fun m hm z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | he
    · exact ht m (by omega)
    · exact hu m (by omega) he

theorem subgroup_sandwich {V : Type*} [AddCommGroup V] {read : ℕ → Set V}
    {L : AddSubgroup V} {s : Finset V} (hgen : AddSubgroup.closure (s : Set V) = L)
    {m : ℕ} (hlo : (s : Set V) ⊆ read m) (hhi : read m ⊆ L) :
    AddSubgroup.closure (read m) = L := by
  apply le_antisymm ((AddSubgroup.closure_le L).2 hhi)
  rw [← hgen]
  exact AddSubgroup.closure_mono hlo

end ClassSchedule
end KSFinal
