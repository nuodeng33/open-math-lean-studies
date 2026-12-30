import KSFinalPsBudget

namespace KSFinal
namespace ClassSchedule

variable {R P : Type*} [CommRing R] [AddCommGroup P] {d : ℕ}

/-- The threshold for the geometric complement is independent of
the power maps used later. No homomorphism identifying different source rings is needed. -/
theorem schedule_single (A : Rules R P d) {v : R} (hv : A.rk v = 0)
    {e : ℕ} (he : 0 < e) {C : ℕ} {test : ℕ → Prop}
    (h : ∀ m ≥ C, e ∣ m.factorial → A.G (base d A.l (m/2) + v) → test m) :
    ∃ M : ℕ, ∀ m ≥ M, test m := by
  obtain ⟨t,ht⟩ := single A hv
  exact ⟨C + e + 2*t, fun m hm => h m (by omega) (covers he (by omega))
    (ht _ (by omega))⟩

theorem schedule_exact (A : Rules R P d) {v : R} (hv : A.rk v = 0)
    (hd : A.det v = 0) {e : ℕ} (he : 0 < e) {C : ℕ} {test : ℕ → Prop}
    (h : ∀ m ≥ C, e ∣ m.factorial → ExactAt A v m → test m) :
    ∃ M : ℕ, ∀ m ≥ M, test m := by
  obtain ⟨t,ht⟩ := exact_eventual A hv hd
  exact ⟨C + e + t, fun m hm => h m (by omega) (covers he (by omega))
    (ht _ (by omega))⟩

end ClassSchedule
end KSFinal
