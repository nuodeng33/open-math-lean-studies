import LiftWitnessExact

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

variable {K C : Type*} [AddCommGroup K] (p : Input H K C)

variable {A R D : Type*} [AddCommGroup A] [AddCommGroup R] [AddCommGroup D]
   (d : Diagram A (H 0) R D) (q : PowerLaw d)

variable (cover : ∀ v, v ∈ p.allowed ↔ ∃ a, d.ch a = v)

include cover in
theorem geometric_series (x : Table H) :
    (∃ z, p.restrict z = x) ↔
    ∀ i, (cuspEquiv p d q cover (QuotientAddGroup.mk' p.restrict.range x) i : D) = 0 := by
  simp only [bridge_coord,simultaneous p d cover]

theorem continuous_level {l s : ℕ} (hl : 2 ≤ l) (hs : 0 < s)
    (earlier : ∀ r : ℕ, 0 < r → r < s → ∀ v : H r, v = 0) {v : H s} (hv : v ≠ 0) :
    (∀ x : ℕ → Coeffs H, Compatible x ↔ ∃! a, series a = x) ∧
    IsLeast {m : ℕ | l ≤ m ∧ settled H l m} (l + 1 + (l-2)/s) :=
  ⟨arbitrary_limit, first_least hl hs earlier hv⟩

theorem three_terms {L : Type*} [CommRing L] [IsDomain L] [CharZero L]
    (j : ℕ) (a : ℕ → L) (u : List (L × List Letter)) :
    rise j (1:L) ≠ face (2*j+1) a ∧ (cycleScore j : L) ≠ barSum u ∧
    (∀ b : List ℕ, (∀ i ∈ b, i ≤ 3) → b.length = 2*(j+1) → b.sum < 6*(j+1)+1) :=
  ⟨two_left j a,all_lengths j u,lower_room _⟩

end LiftWitness
