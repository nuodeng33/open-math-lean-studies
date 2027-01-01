import HodgeWindowPrice

namespace HodgeWindow

variable (K : Type*) [Field K]

theorem nineteen {B : Type*} [Fintype B] (q : B → ℕ) :
    (∃ z : Slot q → Fin 19 → K, Function.Injective (plain q z)) ↔
      19 ≤ ∑ b, q b := by
  simpa using plain_cost (I:=Fin 19) (K:=K) q

theorem twenty {B : Type*} [Fintype B] (q : B → ℕ) :
    (∃ z : Slot q → Fin 19 → K, Function.Injective (rows q z)) ↔
      20 ≤ ∑ b, q b ∧ ∃ b, 2 ≤ q b := by
  simpa using exact_cost (I:=Fin 19) (K:=K) q

def equalDepth (a n : ℕ) : Prop :=
  ∃ z : Slot (fun _ : Fin a => n) → Fin 19 → K,
    Function.Injective (rows (fun _ : Fin a => n) z)

theorem common_depth (a n : ℕ) : equalDepth K a n ↔ 20 ≤ a*n ∧ 2 ≤ n := by
  unfold equalDepth
  rw [twenty]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  constructor
  · rintro ⟨h, _, hn⟩
    exact ⟨h, hn⟩
  · rintro ⟨h, hn⟩
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro e; rw [e, zero_mul] at h; omega)
    exact ⟨h, ⟨0, ha⟩, hn⟩

theorem single (n : ℕ) : equalDepth K 1 n ↔ 20 ≤ n := by
  rw [common_depth, one_mul]
  omega

theorem joint (a : ℕ) : equalDepth K a 2 ↔ 10 ≤ a := by
  rw [common_depth]
  omega

end HodgeWindow
