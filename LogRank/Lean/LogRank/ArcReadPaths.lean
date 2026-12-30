module

public import LogRank.ArcReadStep

/-! Finite induction on the number of unresolved slots.  In the inverse
direction the potential is twice the cutoff minus the number of old slots
and twice the number of corrected slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k n m s : ℕ}
    {f : Coef Z d} {X A L : ℝ} {G H K : Op Z d} {B : Bi Z d}


private theorem assemble {u v : ℝ} {j : ℕ}
    (hu : u ≤ (4:ℝ)^j * X) (hv : v ≤ (4:ℝ)^j * X) :
    2*(u+v) ≤ (4:ℝ)^(j+1)*X := by
  exact (mul_le_mul_of_nonneg_left (add_le_add hu hv)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by rw [pow_succ]; ring)

private theorem stretch (hx : 0 ≤ X) (hn : n ≤ m) :
    (4:ℝ)^n * X ≤ (4:ℝ)^m * X :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hx

private theorem four (k : ℕ) : (2:ℝ)^(4*k) = 4^(2*k) := by
  rw [show 4*k=2*(2*k) by omega,pow_mul]
  norm_num

theorem march (T : ℕ → ℕ → ℝ) (hx : 0 ≤ X)
    (hz : ∀ n m, k < n+m → T n m = 0)
    (hr : ∀ n m, T n (m+1) ≤ 2*(T (n+1) m + T (n+2) m))
    (hb : ∀ i, 1 ≤ i → i ≤ k → T i 0 ≤ X)
    (hs : 1 ≤ s) (hk : s ≤ k) :
    T 0 s ≤ (2:ℝ)^(4*k)*X := by
  have base (i : ℕ) (hi : 1 ≤ i) : T i 0 ≤ X := by
    by_cases h : i ≤ k
    · exact hb i hi h
    rw [hz i 0 (by omega)]
    exact hx
  have walk (m n : ℕ) (hp : 1 ≤ n+m) : T n m ≤ (4:ℝ)^m * X := by
    induction m generalizing n with
    | zero => simpa using base n hp
    | succ m ih =>
      exact (hr n m).trans (assemble (ih _ (by omega)) (ih _ (by omega)))
  rw [four]
  exact (walk s 0 (by omega)).trans (stretch hx (by omega))

theorem unbend (T : ℕ → ℕ → ℝ) (hx : 0 ≤ X)
    (hz : ∀ n m, k < n+m → T n m = 0)
    (hr : ∀ n m, T (n+1) m ≤ 2*(T n (m+1) + T (n+2) m))
    (hb : ∀ i, 1 ≤ i → i ≤ k → T 0 i ≤ X)
    (hs : 1 ≤ s) :
    T s 0 ≤ (2:ℝ)^(4*k)*X := by
  have base (i : ℕ) (hi : 1 ≤ i) : T 0 i ≤ X := by
    by_cases h : i ≤ k
    · exact hb i hi h
    rw [hz 0 i (by omega)]
    exact hx
  have walk (j n m : ℕ) (hp : 1 ≤ n+m) (hj : 2*k ≤ n + 2*m + j) :
      T n m ≤ (4:ℝ)^j * X := by
    induction j generalizing n m with
    | zero =>
      rw [pow_zero,one_mul]
      by_cases hn : n = 0
      · subst n
        exact base m (by omega)
      rw [hz n m (by omega)]
      exact hx
    | succ j ih =>
      cases n with
      | zero =>
        have hh := stretch (n := 0) (m := j+1) hx (Nat.zero_le _)
        rw [pow_zero,one_mul] at hh
        exact (base m (by omega)).trans hh
      | succ n =>
        exact (hr n m).trans (assemble (ih _ _ (by omega) (by omega))
          (ih _ _ (by omega) (by omega)))
  rw [four]
  exact walk _ _ _ (by omega) (by omega)

end LogRank.Square.Fast.Arc
