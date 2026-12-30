import KSFinalRjTower

namespace KSFinal
noncomputable section
namespace RamifiedJet
open PowerSeries

variable {K : Type*} [Field K] {q e r D h : ℕ}

theorem actual_cover (K : Type*) [Field K] (hq : e ≤ q) :
    Cover D h (t K q ^ e) ↔ D ^ h ∣ e := by
  rw [cover_iff,root_iff K hq]

theorem actual_vertical (K : Type*) [Field K] (q e D h : ℕ) :
    Vertical D h (t K q ^ e) ↔ q < e * D ^ (h+1) := by
  rw [vertical_iff,← pow_mul,monomial_zero]

/-- A test returning the label of the horizontal tower and excluding
that of the vertical tower must pay both lower bounds at the same time. -/
theorem simultaneous_lower {K : Type*} [Field K] (hD : 0 < D) (he : 0 < e)
    (hc : Cover D h (t K q ^ e)) (hv : ¬ Vertical D h (t K q ^ e)) :
    D ^ h ≤ e ∧ D ^ h * D ^ (h+1) ≤ q := by
  rw [actual_vertical,not_lt] at hv
  have hh : e ≤ q := (Nat.le_mul_of_pos_right e (pow_pos hD _)).trans hv
  have hl := Nat.le_of_dvd he ((actual_cover K hh).1 hc)
  exact ⟨hl, (Nat.mul_le_mul_right _ hl).trans hv⟩

theorem simultaneous_attainment (K : Type*) [Field K] (hD : 0 < D) (h : ℕ) :
    let q := D ^ h * D ^ (h+1)
    Cover D h (t K q ^ (D ^ h)) ∧ ¬ Vertical D h (t K q ^ (D ^ h)) := by
  dsimp
  rw [actual_cover K (Nat.le_mul_of_pos_right _ (pow_pos hD _)),actual_vertical]
  exact ⟨dvd_refl _,lt_irrefl _⟩

end RamifiedJet
end
end KSFinal
