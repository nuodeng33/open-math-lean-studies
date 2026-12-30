import Std

/-!
The integer recurrence underlying KummerInput/157. Index zero of a row is
the first negative twist. Row zero represents the complete intersection
surface. Each subsequent row represents an increase in dimension by one.
The curve estimates and the existence of a flag are geometric inputs.
-/
namespace Cycle.Flag

def EventuallyZero (f : Nat → Nat) : Prop := ∃ t, ∀ k ≥ t, f k = 0
def Capped (f : Nat → Nat) (L B : Nat) : Prop :=
  (∀ k, f k ≤ B) ∧ (∀ k ≥ L, f k = 0)

theorem cutoff {f : Nat → Nat} {J B : Nat}
    (height : ∀ k, f k ≤ B) (drop : ∀ k ≥ J, f (k+1) = 0 ∨ f (k+1) < f k) :
    Capped f (J+B) B := by
  refine ⟨height,?_⟩
  have aux : ∀ i, f (J+i) = 0 ∨ f (J+i)+i ≤ B := by
    intro i
    induction i with
    | zero => exact Or.inr (height _)
    | succ i ih =>
      have h := drop (J+i) (by omega)
      rw [← Nat.add_assoc J i 1]
      omega
  intro k hk
  have h := aux (k-J)
  rw [Nat.add_sub_of_le (by omega : J ≤ k)] at h
  omega

theorem inherit {f g : Nat → Nat} {L B : Nat}
    (cap : Capped f L B) (event : EventuallyZero g)
    (step : ∀ k, g k ≤ g (k+1) + f k) :
    Capped g L (L*B) := by
  obtain ⟨hB,hL⟩ := cap
  obtain ⟨t,ht⟩ := event
  have endg : ∀ k ≥ L, g k = 0 := by
    have van : ∀ j k, L ≤ k → t ≤ k+j → g k = 0 := by
      intro j
      induction j with
      | zero => exact fun k _ h => ht k h
      | succ j ih =>
        intro k hk he
        have h := ih (k+1) (by omega) (by omega)
        have h' := step k
        rw [h,hL k hk] at h'
        omega
    exact fun k hk => van t k hk (by omega)
  refine ⟨?_,endg⟩
  have aux : ∀ j k, L ≤ k+j → g k ≤ j*B := by
    intro j
    induction j with
    | zero =>
      intro k hk
      rw [endg k hk,Nat.zero_mul]
      exact Nat.le_refl _
    | succ j ih =>
      intro k hk
      have h := ih (k+1) (by omega)
      rw [Nat.succ_mul]
      exact Nat.le_trans (step k) (Nat.add_le_add h (hB k))
  exact fun k => aux L k (by omega)

theorem flag {f : Nat → Nat → Nat} {L B n : Nat}
    (cap : Capped (f 0) L B)
    (event : ∀ j < n, EventuallyZero (f (j+1)))
    (step : ∀ j < n, ∀ k, f (j+1) k ≤ f (j+1) (k+1) + f j k) :
    Capped (f n) L (L^n * B) := by
  induction n with
  | zero => simpa using cap
  | succ n ih =>
    have h := ih (fun j hj => event j (by omega)) (fun j hj => step j (by omega))
    rw [Nat.pow_succ,Nat.mul_comm (L^n),Nat.mul_assoc]
    exact inherit h (event n (by omega)) (step n (by omega))

theorem sections {f : Nat → Nat → Nat} {s : Nat → Nat} {L B n a : Nat}
    (hl : 1 ≤ L)
    (cap : Capped (f 0) L B)
    (event : ∀ j < n, EventuallyZero (f (j+1)))
    (step : ∀ j < n, ∀ k, f (j+1) k ≤ f (j+1) (k+1) + f j k)
    (base : a ≤ s 0 + B)
    (lift : ∀ j < n, s j ≤ s (j+1) + f (j+1) 0) :
    a ≤ s n + (n+1) * (L^n * B) := by
  induction n with
  | zero => simpa using base
  | succ n ih =>
    have h := ih (fun j hj => event j (by omega)) (fun j hj => step j (by omega))
                 (fun j hj => lift j (by omega))
    have h' := lift n (by omega)
    have h'' := (flag cap event step).1 0
    have h₁ : L^n * B ≤ L^(n+1) * B := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hl)
    have h₂ := Nat.mul_le_mul_left (n+1) h₁
    rw [Nat.succ_mul (n+1)]
    omega

theorem rank {f : Nat → Nat → Nat} {s : Nat → Nat} {J B n a : Nat}
    (hl : 1 ≤ J+B)
    (height : ∀ k, f 0 k ≤ B)
    (drop : ∀ k ≥ J, f 0 (k+1) = 0 ∨ f 0 (k+1) < f 0 k)
    (event : ∀ j < n, EventuallyZero (f (j+1)))
    (step : ∀ j < n, ∀ k, f (j+1) k ≤ f (j+1) (k+1) + f j k)
    (base : a ≤ s 0 + B)
    (lift : ∀ j < n, s j ≤ s (j+1) + f (j+1) 0)
    (stop : s n = 0) :
    a ≤ (n+1) * (J+B)^(n+1) := by
  have h := sections hl (cutoff height drop) event step base lift
  rw [stop,Nat.zero_add] at h
  rw [Nat.pow_succ]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

theorem exponent {a m K d C : Nat}
    (r : a ≤ m * K^m) (budget : a * K ≤ C * d) :
    a^(m+1) ≤ (m * C^m) * d^m := by
  calc
    a^(m+1) = a * a^m := by rw [Nat.pow_succ,Nat.mul_comm]
    _ ≤ m * K^m * a^m := Nat.mul_le_mul_right _ r
    _ = m * (a * K)^m := by rw [Nat.mul_assoc, Nat.mul_pow, Nat.mul_comm (K^m)]
    _ ≤ m * (C * d)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left budget m)
    _ = m * C^m * d^m := by rw [Nat.mul_pow, Nat.mul_assoc]

#print axioms cutoff
#print axioms inherit
#print axioms flag
#print axioms sections
#print axioms rank
#print axioms exponent

end Cycle.Flag
