module

public import LogRank.MatchScaleBounds

/-! Rates, time budgets and the integer parameters of the staircase. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

def Rate (n a b : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ n ∧ b ≤ 8*a ∧ 4*b+1 ≤ (16*a-4)*4 ∧
    (4*b+2)*n ≤ (16*a-6)*(2*n-1)

def Allowed (n p a t : ℕ) : Prop :=
  64*a*(n*p) ≤ 64*(n*p)+(2*n+9)*t

inductive Run (z n p : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (t m : ℕ) : Run z n p t 0 m m
  | step {a b t j m l : ℕ} (hr : Rate n a b) (hc : a+z ≤ n) (ha : Allowed n p a t)
      (hm : 10 ≤ m) (hf : 16*a ≤ m+b+3)
      (rest : Run z n p (t+1) j m l) : Run z n p t (j+1) (m+b) l

def duration (n p : ℕ) := 32*n*p+4*n

def capacity (n : ℕ) := 256*(n-2)^2

def first (z n p : ℕ) := 10+16*n+128*p*(n+z)*(n-z-1)

end LogRank.Oriole
