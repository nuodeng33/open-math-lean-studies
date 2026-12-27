module

public import LogRank.UniformExpansion

/-! A common power at which adjoining the control space is cheap.
The exponent can be large. Only its logarithm enters the description. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exceptional

open ProductGrowth Relations
variable {X T : Type} {H K J N : ℕ} {P : Space X}

theorem slow_step (a : ℕ → ℕ) (hp : ∀ j, 0 < a j)
    (hsize : a J ≤ 2^N) (hj : N*(K+1) < J) :
    ∃ i < J, K*a (i+1) ≤ (K+1)*a i := by
  by_contra! h
  have hh (i : ℕ) (hi : i ≤ J) : 2^i ≤ a i ^ (K+1) := by
    induction i with
    | zero => exact Nat.pow_pos (hp 0)
    | succ i ih =>
      rw [pow_succ']
      apply (Nat.mul_le_mul_left 2 (ih (by omega))).trans
      apply Sparse.double_le_pow (hp i) (Nat.succ_pos _)
      rw [Nat.succ_mul K (a (i+1))]
      exact Nat.add_le_add_right (h i hi).le _
  apply (Nat.pow_lt_pow_right (by decide : 1 < 2) hj).not_ge
  rw [pow_mul]
  exact (hh _ le_rfl).trans (Nat.pow_le_pow_left hsize _)

def length (H : ℕ) := 2^(20*H)
def budget (H : ℕ) := 64*H^2
def cost (H : ℕ) := 64*(budget H)^3+512*H^2

theorem length_bound (hp : 0 < H) : 462*H^2*(budget H+1) < length H := by
  have h₁ : 1 ≤ H^2 := pow_pos hp _
  have h₂ : budget H + 1 ≤ 65*H^2 := by unfold budget; omega
  calc
    _ ≤ 462*H^2*(65*H^2) := Nat.mul_le_mul_left _ h₂
    _ = (462*65)*H^4 := by ring
    _ ≤ 2^15*(2^H)^4 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2^(15+H*4) := by rw [← pow_mul,pow_add]
    _ < length H := Nat.pow_lt_pow_right (by decide) (by omega)

theorem budget_bound (hp : 0 < H) : 21*H+H+1 ≤ budget H := by
  have h₁ : H ≤ H^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hp
  unfold budget
  omega

theorem encoded_power (h : Encoded P H) (hj : J ≤ length H) :
    Encoded (P^J) (21*H) := (h.power J hj).mono (by omega)

theorem last_power [Fintype X] (h : Encoded P H) (hp : 0 < H) :
    dim (P^length H) ≤ 2^(462*H^2) := by
  apply (encoded_power h le_rfl).size.trans
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_right _ (show 21*H+1 ≤ 22*H by omega)).trans_eq (by ring)

theorem nested {U : Space X} (hu : 1 ≤ U) {i j : ℕ} (h : i ≤ j) : U^i ≤ U^j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [pow_succ]
    exact ih.trans (by simpa only [mul_one] using prod_le (le_rfl : U^j ≤ U^j) hu)

theorem unit_power {U : Space X} (hu : 1 ≤ U) (i : ℕ) : 1 ≤ U^i := by
  simpa only [pow_zero] using nested hu (Nat.zero_le i)

theorem choose_power [Fintype X] [Nonempty X]
    (h : Encoded P H) (h₁ : 1 ≤ P) (hp : 0 < H) :
    ∃ i < length H, budget H * dim (P^(i+1)) ≤ (budget H+1) * dim (P^i) :=
  slow_step (fun i => dim (P^i)) (fun i => dim_pos (unit_power h₁ i))
    (last_power h hp) (length_bound hp)

end LogRank.Exceptional
