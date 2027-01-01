import WidthTail

namespace WidthTransfer

def stride (b R i : ℕ) := min R (b-i*R)

theorem packed (b R k : ℕ) : lengthAt (stride b R) k = min (k*R) b := by
  induction k with
  | zero => simp [lengthAt]
  | succ k ih =>
    rw [lengthAt, ih, stride, Nat.succ_mul]
    omega

theorem blocks {b R : ℕ} (hb : 1 ≤ b) (hR : 1 ≤ R) :
    lengthAt (stride b R) (width b R) = b ∧
    (∀ j < width b R, 1 ≤ stride b R j ∧ stride b R j ≤ R) := by
  constructor
  · rw [packed, min_eq_right]
    exact Nat.le_of_not_gt fun hg => (Nat.lt_irrefl _) ((shorter hR hb).2 hg)
  intro j hj
  have hp := (shorter hR hb).1 hj
  unfold stride
  omega

theorem group_limit {a b k h A B j : ℕ} (hk : k < a*b)
    (hu : a*B ≤ h) (hl : h ≤ k+(a-1)*A) (hj : j ≤ B-A) :
    j < b := by
  have hs : (a-1)*A ≤ a*A := Nat.mul_le_mul_right _ (by omega)
  have he := Nat.mul_le_mul_left a hj
  rw [Nat.mul_sub] at he
  by_contra! hw
  have hc := Nat.mul_le_mul_left a hw
  omega

theorem subgroup {b j : ℕ} (h e : ℕ) (hj : j < b) :
    (b*h+(e*b+1)*j) % b = j := by
  rw [Nat.mul_comm e b, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← Nat.add_assoc,
      ← Nat.mul_add, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem degree_separate {a b k h A B j h' A' B' j' : ℕ}
    (hb : 1 ≤ b) (hk : k < a*b)
    (hu : a*B ≤ h) (hl : h ≤ k+(a-1)*A) (hj : j ≤ B-A)
    (hu' : a*B' ≤ h') (hl' : h' ≤ k+(a-1)*A') (hj' : j' ≤ B'-A')
    (he : b*h+((a-2)*b+1)*j=b*h'+((a-2)*b+1)*j') :
    h=h' ∧ j=j' := by
  have hp := congrArg (·%b) he
  rw [subgroup _ _ (group_limit hk hu hl hj),
      subgroup _ _ (group_limit hk hu' hl' hj')] at hp
  subst j'
  exact ⟨Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel he),rfl⟩

theorem exact_level {a m b : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) (hb : 2 ≤ b) :
    let R := cut (a*m) (2*a-2)
    (lengthAt (stride b R) (width b R) = b ∧
      (∀ j < width b R, 1 ≤ stride b R j ∧ stride b R j ≤ R)) ∧
    (∀ k < width b R, ∀ i j i' j', j ≤ k*R → j' ≤ k*R →
     cost b (2*a-2) i j = cost b (2*a-2) i' j' → i=i' ∧ j=j') := by
  obtain ⟨h₁,h₂⟩ := lengths ha hm
  have hR := (split h₁ h₂).1
  have hb' : 1 ≤ b := by omega
  exact ⟨blocks hb' hR, fun _ hk _ _ _ _ => separate hb' hR hk⟩

end WidthTransfer
