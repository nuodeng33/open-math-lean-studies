import KSFinalPsIntegral

namespace KSFinal
namespace ClassSchedule

/-- For each class the source does not change with the degree.
Different classes may have different K-rings, Picard groups, and ramification orders.
The first option uses a half-degree background. The second fixes determinant. -/
inductive Supply (d : ℕ) (test : ℕ → Prop) : Prop where
  | reduced {R P : Type*} [CommRing R] [AddCommGroup P]
      (A : Rules R P d) (v : R) (e C : ℕ) (hv : A.rk v = 0) (he : 0 < e)
      (h : ∀ m ≥ C, e ∣ m.factorial → A.G (base d A.l (m/2) + v) → test m)
  | fixed {R P : Type*} [CommRing R] [AddCommGroup P]
      (A : Rules R P d) (v : R) (e C : ℕ) (hv : A.rk v = 0) (hd : A.det v = 0)
      (he : 0 < e) (h : ∀ m ≥ C, e ∣ m.factorial → ExactAt A v m → test m)

theorem supplied {d : ℕ} {test : ℕ → Prop} (h : Supply d test) :
    ∃ M : ℕ, ∀ m ≥ M, test m := by
  cases h with
  | reduced A v e C hv he lift => exact schedule_single A hv he lift
  | fixed A v e C hv hd he lift => exact schedule_exact A hv hd he lift

theorem integral_schedule {V : Type*} [AddCommGroup V] {L : AddSubgroup V}
    {read : ℕ → Set V} {s : Finset V} {d D : ℕ}
    (hgen : AddSubgroup.closure (s : Set V) = L)
    (h : Contact L read D) (supply : ∀ v ∈ L, Supply d (fun m => v ∈ read m)) :
    (∃ M : ℕ, ∀ m ≥ M, AddSubgroup.closure (read m) = L) ∧
    (∀ v : V, v ∈ L ↔ ∃ M : ℕ, ∀ m ≥ M, v ∈ read m) := by
  have hp := fun v hv => supplied (supply v hv)
  refine ⟨eventual_group hgen h (fun v hv => hp v ?_),eventual_iff h hp⟩
  rw [← hgen]
  exact AddSubgroup.subset_closure hv

end ClassSchedule
end KSFinal
