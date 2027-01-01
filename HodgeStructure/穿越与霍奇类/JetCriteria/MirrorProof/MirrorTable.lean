import MirrorDiff

namespace Mirror
namespace Flow
variable {K : Type*} [Field K]

/-- Differentiation in a common parameter, with the pairings of the
 successive derivatives taken in the individual parameter x. -/
structure Table (F : Flow K) (x : K) (n : ℕ) where
  B : ℕ → ℕ → K
  van : ∀ i j, i+j < n → B i j = 0
  rule : ∀ i j, F.D (B i j) = F.D x * (B (i+1) j + B i (j+1))
  sign : B (n+1) 0 = (-1:K)^n * B 0 (n+1)
  dx : F.D x ≠ 0
  top : B 0 n ≠ 0
  equation :
    2 * (1-x^(n+2)) * B 0 (n+1) =
      ((n:K)+1) * ((n:K)+2) * x^(n+1) * B 0 n

namespace Table
variable {F : Flow K} {x : K} {n : ℕ} (T : F.Table x n)
def Y := T.B 0 n

theorem anti (i j : ℕ) (h : i+j = n) :
    T.B i j = (-1:K)^i * T.Y := by
  induction i generalizing j with
  | zero =>
    have hj : j = n := by omega
    simp [hj,Y]
  | succ i ih =>
    have eq := T.rule i j
    have hz : F.D 0 = 0 := by rw [← sub_self (1:K), F.sub, sub_self, sub_self]
    rw [T.van i j (by omega), hz] at eq
    have e := (mul_eq_zero.mp eq.symm).resolve_left T.dx
    rw [ih (j+1) (by omega)] at e
    rw [pow_succ]
    linear_combination e

theorem next (i j : ℕ) (h : i+j = n+1) :
    F.D x * T.B i j = (-1:K)^i * (F.D x * T.B 0 (n+1) - (i:K) * F.D T.Y) := by
  induction i generalizing j with
  | zero =>
    have hj : j = n+1 := by omega
    simp [hj]
  | succ i ih =>
    have eq := T.rule i j
    have hm : F.D (-1) = 0 := by
      have hz : F.D 0 = 0 := by rw [← sub_self (1:K), F.sub, sub_self, sub_self]
      rw [← zero_sub, F.sub, hz, F.one, sub_zero]
    rw [T.anti i j (by omega), F.prod, F.stationary (-1) hm, zero_mul, zero_add,
        mul_add, ih (j+1) (by omega)] at eq
    rw [pow_succ, Nat.cast_succ]
    linear_combination -eq

theorem boundary :
    2 * F.D x * T.B 0 (n+1) = ((n:K)+1) * F.D T.Y := by
  have e := T.next (n+1) 0 (by omega)
  rw [T.sign, pow_succ, Nat.cast_succ] at e
  apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero (α:=K))))
  linear_combination e

theorem yukawa [CharZero K] :
    F.D (T.Y * (1-x^(n+2))) = 0 := by
  have hn : (n:K) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [F.prod,F.sub,F.one,F.power x (n+1),Nat.cast_succ]
  apply mul_left_cancel₀ hn
  have eq := T.equation
  change _ = ((n:K)+1) * ((n:K)+2) * x^(n+1) * T.Y at eq
  linear_combination F.D x * eq - (1-x^(n+2)) * T.boundary

end Table
end Flow
end Mirror
