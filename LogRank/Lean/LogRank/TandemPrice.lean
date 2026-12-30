module

public import LogRank.TandemRun

/-! Separate prices for the two sides after completing all transitions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tandem

open Finset
open scoped Classical
variable {X Y S : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {m h q k : ℕ}

def price (m h q k : ℕ) := q*k*(2*m)+m*charge m h

theorem choose_price (P : X → Finset Y) (s₀ : S) (step : S → X → S)
    (live : ℕ → S → Finset X) (Inv : ℕ → S → Finset Y → Prop)
    (hm : 1 ≤ m) (hp : ∀ x, Fintype.card Y ≤ 2^q * (P x).card)
    (h0 : live 0 s₀ = univ)
    (hstep : ∀ j < m, ∀ s T, T ⊆ live j s → T.Nonempty →
      ∃ x ∈ T, T.card ≤ 2^h * (T ∩ live (j+1) (step s x)).card)
    (hi : Inv 0 s₀ univ)
    (hn : ∀ j < m, ∀ s U x, Inv j s U → x ∈ live j s →
      Inv (j+1) (step s x) (U ∩ P x)) (k : ℕ) :
    ∃ s U, Inv m s U ∧ Fintype.card Y^k * Fintype.card X^m ≤
      2^(price m h q k) * (U.card^k * (live m s).card^m) := by
  obtain ⟨s,U,hI,hw⟩ := run P s₀ step live Inv hm hp h0 hstep hi hn k m le_rfl
  refine ⟨s,U,hI,?_⟩
  rw [show 2*m-m=m by omega, two_mul, pow_add] at hw
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fintype.card_pos (α := X)) m)
  rw [← mul_assoc (Fintype.card X ^ m), mul_comm (Fintype.card X ^ m) (Fintype.card Y ^ k),
    mul_assoc]
  apply hw.trans
  rw [mul_left_comm (Fintype.card X ^ m),price,two_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (weight_le P (live m s) U k hm))

theorem split_price {y x u v a b c : ℕ} (hy : 0 < y) (hx : 0 < x)
    (hu : u ≤ y) (hv : v ≤ x) (hm : 0 < m) (hk : 0 < k)
    (ht : y^k * x^m ≤ 2^c * (u^k * v^m)) (ha : c ≤ a*m) (hb : c ≤ b*k) :
    x ≤ 2^a*v ∧ y ≤ 2^b*u := by
  constructor
  · apply (Nat.pow_le_pow_iff_left hm.ne').mp
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hy k)
    apply ht.trans
    rw [mul_pow,← pow_mul,mul_left_comm (y^k)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _))
  · apply (Nat.pow_le_pow_iff_left hk.ne').mp
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hx m)
    apply ht.trans
    rw [mul_pow,← pow_mul,mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _))

end LogRank.Tandem
