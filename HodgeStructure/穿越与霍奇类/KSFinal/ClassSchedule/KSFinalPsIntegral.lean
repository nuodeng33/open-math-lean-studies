import KSFinalPsUniform

namespace KSFinal
namespace ClassSchedule

variable {V : Type*} [AddCommGroup V] {L : AddSubgroup V} {read : ℕ → Set V}

/-- Contact through a specified degree is the geometric input, and may have
exceptions for small degrees. The factorial ramification is paid only once. -/
def Contact (L : AddSubgroup V) (read : ℕ → Set V) (D : ℕ) : Prop :=
  ∃ B C t : ℕ, ∀ m ≥ t, ∀ v ∈ read m, v ∉ L →
    depth D m + 1 ≤ m.factorial * B ^ (C * (m+1)^D)

theorem no_false_read {D : ℕ} (h : Contact L read D) :
    ∃ M : ℕ, ∀ m ≥ M, read m ⊆ L := by
  obtain ⟨B,C,t,h⟩ := h
  refine ⟨B*C+t,fun m hm v hv => ?_⟩
  by_contra hn
  exact not_lt_of_ge (h m (by omega) v hv hn)
    (past_contact (by omega : B*C ≤ m))

/-- A fixed finite set of generators is sufficient.
The ambient group and the subgroup may have torsion. -/
theorem eventual_group {D : ℕ} {s : Finset V}
    (hgen : AddSubgroup.closure (s : Set V) = L)
    (h : Contact L read D)
    (hpos : ∀ v ∈ s, ∃ M : ℕ, ∀ m ≥ M, v ∈ read m) :
    ∃ M : ℕ, ∀ m ≥ M, AddSubgroup.closure (read m) = L := by
  obtain ⟨t,ht⟩ := no_false_read h
  obtain ⟨u,hu⟩ := finite_threshold s hpos
  exact ⟨t+u,fun m hm => subgroup_sandwich hgen (hu m (by omega)) (ht m (by omega))⟩

theorem eventual_iff {D : ℕ} (h : Contact L read D)
    (hpos : ∀ v ∈ L, ∃ M : ℕ, ∀ m ≥ M, v ∈ read m) (v : V) :
    v ∈ L ↔ ∃ M : ℕ, ∀ m ≥ M, v ∈ read m := by
  refine ⟨hpos v,fun he => ?_⟩
  obtain ⟨t,ht⟩ := no_false_read h
  obtain ⟨u,hu⟩ := he
  exact ht (t+u) (by omega) (hu _ (by omega))

end ClassSchedule
end KSFinal
