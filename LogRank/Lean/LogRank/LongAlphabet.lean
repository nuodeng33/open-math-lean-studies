module

public import LogRank.ExactThreshold

/-! The number of alphabet enlargements per stage is fixed by the initial
degree. Only the degree of each enlargement changes from stage to stage. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Rounds

variable {b k j K c s : ℕ}

def longSize (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | j+1, K, c => longSize k j (4*K) (roundsSize (2*K) (2*k) c)

theorem long_jump (d c : ℕ) :
    jump d c + 1 ≤ (c+1)*(2*d+4) := by
  unfold jump keys
  nlinarith only [Nat.zero_le d,Nat.zero_le c]

theorem long_rounds (d t c : ℕ) :
    roundsSize d t c + 1 ≤ (c+1)*(2*d+4)^t := by
  induction t generalizing c with
  | zero => simp [roundsSize]
  | succ t ih =>
    rw [roundsSize,pow_succ' _ t,← Nat.mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_right _ (long_jump d c))

theorem long_alphabet (k : ℕ) (h : lastLength j K ≤ s) (c : ℕ) :
    longSize k j K c + 1 ≤ (c+1)*(2*s+4)^(2*k*j) := by
  induction j generalizing K c with
  | zero => simp [longSize]
  | succ j ih =>
    have hd := two_k_le h
    rw [longSize,show 2*k*(j+1) = 2*k+2*k*j by ring,pow_add,← Nat.mul_assoc]
    apply (ih h _).trans
    apply Nat.mul_le_mul_right
    apply (long_rounds _ _ _).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem last_cap (hk : 1 ≤ k) : lastLength k k ≤ 2^(3*k) := by
  rw [length_eq,show 3*k = 2*k+k by omega,pow_add,pow_mul]
  have he : k-1+1 ≤ 2^(k-1) := Nat.succ_le_of_lt Nat.lt_two_pow_self
  rw [Nat.sub_add_cancel hk] at he
  exact Nat.mul_le_mul_left _ (he.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

theorem long_size_power (hk : 1 ≤ k) :
    longSize k k k k + 1 ≤ 2^(k+(3*k+3)*(2*k*k)) := by
  have h : 2 * 2^(3*k) + 4 ≤ 2^(3*k+3) := by
    rw [pow_add]
    have hp : 1 ≤ 2^(3*k) := Nat.one_le_pow _ _ (by decide)
    omega
  apply (long_alphabet k (last_cap hk) k).trans
  rw [pow_add,pow_mul 2 (3*k+3)]
  exact Nat.mul_le_mul (Nat.succ_le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left h _)

theorem long_size_bound (hk : 1 ≤ k) (hb : 2^limit (2*k) ≤ b) :
    longSize k k k k ≤ b ∧ lastLength k k ≤ b ∧ 2*k*k ≤ b := by
  have h₁ : k+(3*k+3)*(2*k*k) ≤ limit (2*k) := by
    unfold limit
    nlinarith only [Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]
  have h₂ : 2*k*k ≤ limit (2*k) := by
    unfold limit
    nlinarith only [Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]
  have h₃ : 3*k ≤ limit (2*k) := (by omega : 3*k ≤ 64*(2*(2*k)+4)).trans
    (length_price _)
  exact ⟨(Nat.le_succ _).trans ((long_size_power hk).trans (room_power hb h₁)),
    (last_cap hk).trans (room_power hb h₃), room_nat hb h₂⟩

end LogRank.Rounds
