import Mathlib.Data.Nat.Basic

namespace SlopeStep

structure Data where
  q : ℕ
  b : ℕ
  c : ℕ
  growth : 2 ≤ q

namespace Data
variable (S : Data)

/-- A terminal branch records its degree, coefficient error and differential error. -/
inductive Branch : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | exactTerm (t l : ℕ) : Branch 0 t l t l l
  | discard (i t l j : ℕ) (h : l+S.b ≤ j) :
      Branch (i+1) t l 0 j (S.b*i+j)
  | retain (i t l j d e f : ℕ) (h : j < l+S.b)
      (next : Branch i (S.q*t+S.c*j) (l+S.b-j) d e f) :
      Branch (i+1) t l d (j+e) (j+f)

theorem oneStep {t l j : ℕ} (h : j ≤ l+S.b) :
    S.q*t+S.c*j+S.c*(l+S.b-j+S.b) ≤ S.q*(t+S.c*(l+S.b)) := by
  rw [Nat.add_assoc,←Nat.mul_add,show j+(l+S.b-j+S.b)=(l+S.b)+S.b by omega]
  rw [Nat.mul_add S.q]
  apply Nat.add_le_add_left
  rw [←Nat.mul_assoc, Nat.mul_comm S.q S.c, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have := Nat.mul_le_mul_right (l+S.b) S.growth
  omega

theorem terminal {i t l d e f : ℕ} (h : S.Branch i t l d e f) :
    d ≤ S.q^i*(t+S.c*(l+S.b)) ∧ l ≤ e ∧ S.b*i+l ≤ f := by
  induction h with
  | exactTerm => simp
  | discard i t l j h =>
    refine ⟨Nat.zero_le _, ?_, ?_⟩
    · omega
    · rw [Nat.mul_succ S.b]; omega
  | retain i t l j d e f h rest ih =>
    have hs := Nat.mul_le_mul_left (S.q^i) (S.oneStep (t:=t) (Nat.le_of_lt h))
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_succ]
    omega

end Data
end SlopeStep
