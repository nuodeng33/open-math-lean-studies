import LiftWitnessForget

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

theorem first_bound {l m s : ℕ} (hl : 2 ≤ l) (h : l ≤ m) (hs : 0 < s)
    (earlier : ∀ r : ℕ, 0 < r → r < s → ∀ v : H r, v = 0) {v : H s} (hv : v ≠ 0) :
    settled H l m ↔ l + 1 + (l-2)/s ≤ m := by
  rw [first_nonzero h hs earlier hv,Nat.mul_comm s]
  rw [show (l < (m-l)*s+2) ↔ l-2 < (m-l)*s by omega,← Nat.div_lt_iff_lt_mul hs]
  omega

theorem first_least {l s : ℕ} (hl : 2 ≤ l) (hs : 0 < s)
    (earlier : ∀ r : ℕ, 0 < r → r < s → ∀ v : H r, v = 0) {v : H s} (hv : v ≠ 0) :
    IsLeast {m : ℕ | l ≤ m ∧ settled H l m} (l + 1 + (l-2)/s) := by
  have hx : l ≤ l + 1 + (l-2)/s := (Nat.le_succ l).trans (Nat.le_add_right _ _)
  refine ⟨⟨hx,(first_bound hl hx hs earlier hv).mpr le_rfl⟩,?_⟩
  rintro m ⟨hm,he⟩
  exact (first_bound hl hm hs earlier hv).mp he

theorem constant_limit {l m : ℕ} (hl : l ≤ m)
    (vanish : ∀ r : ℕ, 0 < r → ∀ v : H r, v = 0) : settled H l m := by
  apply (settled_iff hl).mpr
  exact fun r hr _ => vanish r hr

end LiftWitness
