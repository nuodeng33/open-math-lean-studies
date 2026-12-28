module

public import LogRank.ShiftPolynomial
public import LogRank.Growth

/-! Explicit polynomial cost in the logarithm of real rank for every fixed binary degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


def limit (d h : ℕ) := 2^(d*(d+1)/2) * (h+1)^d

theorem cost_pos (d h : ℕ) : 1 ≤ cost d h := by
  cases d <;> rw [cost]
  omega

theorem limit_bound (d h : ℕ) : cost d h ≤ limit d h := by
  induction d generalizing h with
  | zero => simp [cost,limit]
  | succ d ih =>
    rw [cost]
    calc
      _ ≤ (1+(2*h+1)) * cost d (2*h) := by
        rw [add_mul 1,one_mul]
        exact Nat.add_le_add_right (cost_pos _ _) _
      _ ≤ 2*(h+1)*limit d (2*h) :=
        Nat.mul_le_mul (by omega) (ih _)
      _ ≤ 2*(h+1)*(2^(d*(d+1)/2)*(2*(h+1))^d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = limit (d+1) h := by
        have he : (d+1)*(d+1+1)/2 = d*(d+1)/2+(d+1) := by
          rw [show (d+1)*(d+1+1) = d*(d+1)+2*(d+1) by ring]
          omega
        rw [limit,he,pow_add,mul_pow,pow_succ 2 d,pow_succ (h+1)]
        ring

theorem profiles_bound [Nonempty Y] (f : X → Y → Bool) (hf : Order d f) :
    profiles f ≤ 2 ^ limit d (height (commMatrix f).rank) := by
  have h : (Paths.signed f).rank ≤ 2 ^ height (commMatrix f).rank :=
    (Paths.signed_rank _).trans (Nat.succ_le_of_lt (lt_two_height _))
  exact (order_rows hf h).trans (Nat.pow_le_pow_right (by decide) (limit_bound _ _))

theorem protocol [Nonempty Y] (f : X → Y → Bool) (hf : Order d f) :
    detCommComplexity f ≤ limit d (height (commMatrix f).rank) + 1 :=
  (computes_row_count f (profiles_bound f hf)).cost_le

/-- An ordinary real-rank bound on the original deterministic communication
cost for polynomial rows on the full binary cube. -/
theorem binary {σ : Type} [Fintype σ] (f : X → (σ → ZMod 2) → Bool)
    (hf : PolynomialRows d f) :
    detCommComplexity f ≤ 2^(d*(d+1)/2) * (height (commMatrix f).rank + 1)^d + 1 :=
  protocol f (polynomial_order hf)

end LogRank.Translates
