module

public import LogRank.TandemBase

/-! Double counting and a power mean inequality give the initial potential. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tandem

open Finset
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] {q p : ℕ}

private theorem power_mean {I : Type} [Fintype I] [Nonempty I] (g : I → ℕ)
    (x b : ℕ) (h : Fintype.card I * x ≤ b * ∑ i, g i) (hp : 1 ≤ p) :
    Fintype.card I * x^p ≤ b^p * ∑ i, (g i)^p := by
  cases p with
  | zero => omega
  | succ n =>
    have ht : (∑ i, g i) ^ (n+1) ≤ Fintype.card I ^ n * ∑ i, g i ^ (n+1) := by
      simpa only [card_univ,Nat.cast_id] using
        pow_sum_le_card_mul_sum_pow (f := g) (s := univ) (fun _ _ => Nat.zero_le _) n
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fintype.card_pos (α := I)) n)
    calc
      _ = (Fintype.card I * x) ^ (n+1) := by rw [mul_pow,pow_succ (Fintype.card I),mul_assoc]
      _ ≤ (b * ∑ i, g i) ^ (n+1) := Nat.pow_le_pow_left h _
      _ ≤ b^(n+1) * (Fintype.card I ^ n * ∑ i, g i ^ (n+1)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ ht
      _ = _ := by rw [mul_left_comm]

theorem start (P : X → Finset Y) (k : ℕ) (hp : 1 ≤ p)
    (hq : ∀ x, Fintype.card Y ≤ 2^q * (P x).card) :
    Fintype.card Y^k * Fintype.card X^p ≤
      2^(q*k*p) * weight P univ univ k p := by
  let g (v : Fin k → Y) := (common P univ univ v).card
  have hs : Fintype.card (Fin k → Y) * Fintype.card X ≤ 2^(q*k) * ∑ v, g v := by
    unfold g
    rw [total,Fintype.card_fun,Fintype.card_fin,mul_comm (Fintype.card Y ^ k),
      ← card_univ (α := X),← smul_eq_mul,← sum_const,mul_sum]
    apply sum_le_sum
    intro x _
    rw [univ_inter,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (hq x) _
  simpa only [Fintype.card_fun,Fintype.card_fin,← pow_mul,weight,g] using
    power_mean g _ _ hs hp

end LogRank.Tandem
