import Init

namespace PairedEndpoints

abbrev Pair := Nat × Nat

def Fails (x y : Pair) : Prop :=
  ∀ e f : Nat, 0 < e → ¬(e * x.1 = f * y.1 ∧ e * x.2 = f * y.2)

theorem by_cross {x y : Pair} (hne : x.1*y.2 ≠ x.2*y.1) : Fails x y := by
  rintro e f he ⟨h1,h2⟩
  apply hne
  apply Nat.eq_of_mul_eq_mul_left he
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, h1, h2]
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem by_order {x y : Pair} (hx : x.2 < x.1) (hy : y.1 ≤ y.2) : Fails x y := by
  rintro e f he ⟨h1,h2⟩
  have hi := Nat.mul_lt_mul_of_pos_left hx he
  have hj := Nat.mul_le_mul_left f hy
  omega

theorem high_two (n : Nat) (hn : 64 ≤ n) :
    Fails (n-9,n-27) (2,6) ∧ Fails (n-9,n-27) (5,15) ∧
    Fails (n-9,n-27) (1,3) ∧ Fails (n-9,n-27) (n,n) := by
  have h : n-27 < n-9 := by omega
  exact ⟨by_order h (by decide), by_order h (by decide), by_order h (by decide),
    by_order h (Nat.le_refl n)⟩

theorem low_two :
    (Fails (23,11) (5,1) ∧ Fails (23,11) (2,6) ∧
      Fails (23,11) (1,19) ∧ Fails (23,11) (32,32)) ∧
    (Fails (23,17) (11,3) ∧ Fails (23,17) (1,9) ∧
      Fails (23,17) (4,4) ∧ Fails (23,17) (32,32)) := by
  repeat' first | apply And.intro | apply by_cross | decide

theorem high_three (n q : Nat) (hn : 27 ≤ n) :
    (Fails (n-10,n-20) (q,q) ∧ Fails (n-10,n-20) (4,8) ∧
      Fails (n-10,n-20) (2,4) ∧ Fails (n-10,n-20) (n,n)) ∧
    (Fails (n-4,n-8) (q,q) ∧ Fails (n-4,n-8) (1,2) ∧
      Fails (n-4,n-8) (n,n)) := by
  have h : n-20 < n-10 := by omega
  have k : n-8 < n-4 := by omega
  exact ⟨⟨by_order h (Nat.le_refl q), by_order h (by decide), by_order h (by decide),
    by_order h (Nat.le_refl n)⟩, by_order k (Nat.le_refl q), by_order k (by decide),
    by_order k (Nat.le_refl n)⟩

theorem low_three :
    Fails (18,9) (6,15) ∧ Fails (18,9) (2,4) ∧
    Fails (18,9) (1,2) ∧ Fails (18,9) (27,27) := by
  repeat' first | apply And.intro | apply by_cross | decide

theorem high_five (n q : Nat) (hn : 25 ≤ n) (hq : 0 < q) :
    Fails (n-6,n-12) (2,4) ∧ Fails (n-6,n-12) (2*q,q) ∧
    Fails (n-6,n-12) (q,2*q) ∧ Fails (n-6,n-12) (n,n) := by
  have h : n-12 < n-6 := by omega
  refine ⟨by_order h (by decide), by_cross ?_, by_order h (by dsimp; omega),
    by_order h (Nat.le_refl n)⟩
  dsimp
  rw [← Nat.mul_assoc]
  exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hq)

end PairedEndpoints
