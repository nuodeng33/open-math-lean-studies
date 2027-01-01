import LiftWitnessCokernel

namespace LiftWitness

/-- Homogeneous pair of cyclic degrees 2r,2r+1 at truncation t^l. -/
def Present (l r w : ℕ) := r*l < w ∧ w < (r+1)*l

instance (l r w : ℕ) : Decidable (Present l r w) := by
  unfold Present
  infer_instance

theorem at_zero (l w : ℕ) : Present l 0 w ↔ 0 < w ∧ w < l := by
  simp [Present]

theorem between {l h m r w : ℕ} (hl : l ≤ h) (hm : h ≤ m)
    (a : Present l r w) (b : Present m r w) : Present h r w :=
  ⟨lt_of_le_of_lt (Nat.mul_le_mul_left r hm) b.1,
   lt_of_lt_of_le a.2 (Nat.mul_le_mul_left (r+1) hl)⟩

theorem upper {l m r w : ℕ} (a : Present l r w) (b : Present m r w) :
    r*m+1 < r*l+l := by
  rw [← Nat.succ_mul]
  exact lt_of_le_of_lt b.1 a.2

theorem cutoff {l m r w : ℕ} (hm : 2*l ≤ m+1)
    (a : Present l r w) (b : Present m r w) : r = 0 := by
  have ha := upper a b
  have hc := upper a a
  by_contra hn
  have hb : m-l ≤ r*(m-l) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)
  rw [Nat.mul_sub] at hb
  omega

theorem witness {l : ℕ} (hl : 2 ≤ l) :
    Present l 1 (2*l-1) ∧ Present (2*l-2) 1 (2*l-1) := by
  simp only [Present, one_mul]
  omega

end LiftWitness
